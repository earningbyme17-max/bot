# yt_queue_bot.py
"""
Telegram downloader bot with:
 - /video  -> show all video formats, allow selecting one, queued download, download progress, friendly messages
 - /audio  -> show all audio formats, same flow
 - /shorts -> like /video but only formats with height <= 720
 - Per-user queue system (sequential downloads per user)
 - Progress: percent, downloaded/total, speed, ETA (friendly)
 - Reject formats estimated > 2GB (shown as 🚫 TOO LARGE)
 - Token-based callbacks to avoid Telegram callback_data length limits
 - Friendly error messages (no raw tracebacks shown to users)
Requirements:
 pip install python-telegram-bot yt-dlp
 Set BOT_TOKEN environment variable.
"""



import os
import sys
import time
import secrets
import tempfile
import shutil
import logging
import asyncio
import concurrent.futures
import json
import hashlib
from typing import Dict, Any, Optional, Tuple, List
from urllib.parse import urlparse
from datetime import datetime, timedelta

from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup
from telegram.ext import Application, CommandHandler, CallbackQueryHandler, MessageHandler, ContextTypes, filters

import yt_dlp
from dotenv import load_dotenv
# ---------------- CONFIG --------
load_dotenv()  # take environment variables from .env file
BOT_TOKEN = os.getenv("BOT_TOKEN")  # Telegram bot token from environment variable
MAX_FILE_MB = 2000            # 2 GB limit to send
CALLBACK_TTL = 60 * 60        # token valid for 1 hour
THREAD_WORKERS = 10           # threadpool for blocking work - increased for heavy load
PROGRESS_UPDATE_INTERVAL = 2  # seconds between progress edits (throttle)
DAILY_LIMIT = 20              # max downloads per user per day
DB_FILE = "bot_database.json"  # lightweight JSON database
CACHE_DIR = "download_cache"  # cache directory for files
# ----------------------------------------

if not BOT_TOKEN:
    print("Set BOT_TOKEN environment variable and re-run.")
    sys.exit(1)

# Logging
logging.basicConfig(level=logging.INFO)
logger = logging.getLogger(__name__)

# ThreadPoolExecutor for blocking operations
executor = concurrent.futures.ThreadPoolExecutor(max_workers=THREAD_WORKERS)

# Pending per-user state while waiting for URL: user_id -> {'type': 'video'|'audio'|'shorts'}
pending_state: Dict[int, Dict[str, Any]] = {}

# Callback token map: token -> {'payload': (tag, format_id, url, est_bytes, ext, note), 'ts': timestamp}
CALLBACK_MAP: Dict[str, Dict[str, Any]] = {}

# Per-user queue and worker tasks
user_queues: Dict[int, asyncio.Queue] = {}      # user_id -> asyncio.Queue
user_workers: Dict[int, asyncio.Task] = {}      # user_id -> worker task

# User stats: user_id -> {'chat_id': int, 'videos': int, 'audios': int, 'shorts': int}
user_stats: Dict[int, Dict[str, Any]] = {}

# Message IDs to delete - keep track of messages to clean up chat
message_history: Dict[int, List[int]] = {}  # user_id -> list of message_ids

# Banned users set - will be loaded from DB
banned_users: set = set()

# Unlimited users set (users without daily download limit) - will be loaded from DB
unlimited_users: set = set()

# Restricted keywords list - will be loaded from DB
restricted_keywords: list = []

# Admin user ID (set this to your telegram user ID for admin commands)
ADMIN_ID = 7189205924  # Replace with your Telegram user ID to enable /ban, /unban

# Load restricted keywords from database
def load_restricted_keywords():
    """Load restricted keywords from database."""
    global restricted_keywords
    db = load_db()
    keyword_list = db.get("_restricted_keywords", [])
    restricted_keywords = keyword_list

# Load banned users from database
def load_banned_users():
    """Load banned users from database."""
    global banned_users
    db = load_db()
    banned_list = db.get("_banned_users", [])
    banned_users = set(banned_list)

# Save banned users to database
def save_banned_users():
    """Save banned users to database."""
    db = load_db()
    db["_banned_users"] = list(banned_users)
    save_db(db)

# Load unlimited users from database
def load_unlimited_users():
    """Load unlimited users from database."""
    global unlimited_users
    db = load_db()
    unlimited_list = db.get("_unlimited_users", [])
    unlimited_users = set(unlimited_list)

# Save unlimited users to database
def save_unlimited_users():
    """Save unlimited users to database."""
    db = load_db()
    db["_unlimited_users"] = list(unlimited_users)
    save_db(db)


# ---------------- Helpers ----------------

def human_size(bytesize: Optional[int]) -> str:
    if not bytesize:
        return "unknown"
    mb = bytesize / 1024 / 1024
    if mb >= 1024:
        return f"{mb/1024:.2f} GB"
    return f"{mb:.1f} MB"


def human_speed(bytes_per_sec: Optional[float]) -> str:
    if not bytes_per_sec or bytes_per_sec <= 0:
        return "unknown"
    kb = bytes_per_sec / 1024
    if kb >= 1024:
        return f"{kb/1024:.2f} MB/s"
    return f"{kb:.1f} KB/s"


def human_eta(seconds: Optional[float]) -> str:
    if seconds is None or seconds < 0:
        return "unknown"
    seconds = int(seconds)
    if seconds < 60:
        return f"{seconds}s"
    mins = seconds // 60
    secs = seconds % 60
    if mins < 60:
        return f"{mins}m {secs}s"
    hours = mins // 60
    mins = mins % 60
    return f"{hours}h {mins}m"


def make_token(tag: str, fmt: str, url: str, est_bytes: Optional[int], ext: str, note: str) -> str:
    token = secrets.token_urlsafe(10)
    CALLBACK_MAP[token] = {
        "payload": (tag, fmt, url, est_bytes, ext, note),
        "ts": time.time()
    }
    return token


def lookup_token(token: str):
    entry = CALLBACK_MAP.get(token)
    if not entry:
        return None
    return entry["payload"]


def cleanup_tokens():
    now = time.time()
    for k in list(CALLBACK_MAP.keys()):
        if now - CALLBACK_MAP[k]["ts"] > CALLBACK_TTL:
            CALLBACK_MAP.pop(k, None)


# -------- Database & Cache Functions --------

def load_db() -> Dict[str, Any]:
    """Load database from JSON file."""
    if os.path.exists(DB_FILE):
        try:
            with open(DB_FILE, "r") as f:
                return json.load(f)
        except Exception:
            return {}
    return {}


def save_db(db: Dict[str, Any]):
    """Save database to JSON file."""
    try:
        with open(DB_FILE, "w") as f:
            json.dump(db, f, indent=2)
    except Exception as e:
        logger.exception(f"Failed to save DB: {e}")


def init_cache_dir():
    """Initialize cache directory."""
    os.makedirs(CACHE_DIR, exist_ok=True)


def get_daily_downloads(user_id: int) -> int:
    """Get today's download count for user."""
    db = load_db()
    user_key = str(user_id)
    if user_key not in db:
        return 0
    
    user_data = db[user_key]
    today = datetime.now().strftime("%Y-%m-%d")
    
    # Reset if date changed
    if user_data.get("last_download_date") != today:
        user_data["daily_count"] = 0
        user_data["last_download_date"] = today
        save_db(db)
    
    return user_data.get("daily_count", 0)


def increment_daily_downloads(user_id: int):
    """Increment daily download count."""
    db = load_db()
    user_key = str(user_id)
    
    if user_key not in db:
        db[user_key] = {"daily_count": 0, "last_download_date": "", "history": []}
    
    user_data = db[user_key]
    today = datetime.now().strftime("%Y-%m-%d")
    
    if user_data.get("last_download_date") != today:
        user_data["daily_count"] = 0
        user_data["last_download_date"] = today
    
    user_data["daily_count"] = user_data.get("daily_count", 0) + 1
    save_db(db)


def add_to_history(user_id: int, url: str, title: str, download_type: str):
    """Add download to user history."""
    db = load_db()
    user_key = str(user_id)
    
    if user_key not in db:
        db[user_key] = {"daily_count": 0, "last_download_date": "", "history": []}
    
    history = db[user_key].get("history", [])
    history.insert(0, {
        "url": url,
        "title": title,
        "type": download_type,
        "timestamp": datetime.now().isoformat()
    })
    # Keep only last 10 downloads
    db[user_key]["history"] = history[:10]
    save_db(db)


def get_cached_file(url: str, format_id: Optional[str] = None, target_codec: Optional[str] = None) -> Optional[str]:
    """Get cached file path for URL if exists and format + conversion target match."""
    # Create cache key from URL + format_id and optional target codec to differentiate qualities
    cache_key_str = f"{url}|{format_id or 'best'}|{target_codec or ''}"
    cache_key = hashlib.md5(cache_key_str.encode()).hexdigest()
    cache_ext = (target_codec or "mp4")
    cache_path = os.path.join(CACHE_DIR, f"{cache_key}.{cache_ext}")
    if os.path.exists(cache_path):
        return cache_path
    return None


def cache_file(url: str, file_path: str, format_id: Optional[str] = None, target_codec: Optional[str] = None) -> str:
    """Cache downloaded file with format information and conversion target."""
    # Create cache key from URL + format_id to differentiate qualities
    cache_key_str = f"{url}|{format_id or 'best'}|{target_codec or ''}"
    cache_key = hashlib.md5(cache_key_str.encode()).hexdigest()
    cache_ext = (target_codec or "mp4")
    cache_full_path = os.path.join(CACHE_DIR, f"{cache_key}.{cache_ext}")
    try:
        shutil.copy2(file_path, cache_full_path)
        return cache_full_path
    except Exception as e:
        logger.warning(f"Failed to cache file: {e}")
        return file_path


async def run_blocking(fn, *args, **kwargs):
    loop = asyncio.get_running_loop()
    return await loop.run_in_executor(executor, lambda: fn(*args, **kwargs))


async def send_file_with_retry(app, chat_id: int, file_path: str, download_type: str, progress_msg_id: int = None, timeout_seconds: int = 600):
    """Send file to user with progress tracking via message edits. Timeout may occur but file usually sends in background."""
    from telegram.error import TimedOut
    
    try:
        file_size = os.path.getsize(file_path)
        last_update_time = time.time()
        last_percentage = 0
        
        async def update_progress(percentage):
            """Update progress message in chat."""
            nonlocal last_percentage
            if abs(percentage - last_percentage) >= 5 or percentage == 100:  # Update every 5% or at 100%
                last_percentage = percentage
                if progress_msg_id:
                    try:
                        await app.bot.edit_message_text(
                            chat_id=chat_id,
                            message_id=progress_msg_id,
                            text=f"📤 **Uploading...** {percentage}%\n📊 {human_size(file_size)}"
                        )
                    except Exception as e:
                        logger.debug(f"Progress update failed: {e}")
        
        # Start upload
        with open(file_path, "rb") as fh:
            if download_type == "audio":
                task = app.bot.send_audio(chat_id=chat_id, audio=fh)
            else:
                task = app.bot.send_video(chat_id=chat_id, video=fh)
            
            # Run with timeout and progress tracking
            try:
                # Schedule progress updates while upload happens
                upload_task = asyncio.create_task(task)
                start_time = time.time()
                
                while not upload_task.done():
                    elapsed = time.time() - start_time
                    # Simulate progress based on time (Telegram uploads usually take 5-30 seconds for reasonable files)
                    # Actual progress depends on Telegram's server response
                    estimated_percentage = min(95, int((elapsed / 20) * 100))  # Reach ~95% in 20 seconds
                    await update_progress(estimated_percentage)
                    await asyncio.sleep(1)
                
                # Wait for actual completion
                result = await asyncio.wait_for(upload_task, timeout=timeout_seconds)
                
            except asyncio.TimeoutError:
                # Timeout doesn't mean failure
                logger.warning(f"Upload took longer than {timeout_seconds}s, but file likely sent in background")
                await update_progress(100)
                return True
        
        # Update final progress
        await update_progress(100)
        
        # Delete progress message after short delay and show success
        if progress_msg_id:
            await asyncio.sleep(1)
            try:
                await app.bot.edit_message_text(
                    chat_id=chat_id,
                    message_id=progress_msg_id,
                    text="✅ **Upload Complete!** 100%"
                )
            except:
                pass
        
        return True
    except (asyncio.TimeoutError, TimedOut) as e:
        # Timeout doesn't mean failure - file likely sent in background
        # Just log and return success to avoid false error messages
        logger.warning(f"Upload took longer than {timeout_seconds}s, but file likely sent in background")
        return True
    except Exception as e:
        # Only raise on actual network/API errors
        logger.exception(f"Upload failed: {e}")
        raise


def is_valid_url(url: str) -> bool:
    """Validate URL format before processing."""
    if not url or not isinstance(url, str):
        return False
    url = url.strip()
    if len(url) < 10:  # Minimum reasonable URL length
        return False
    # Check for basic URL pattern
    try:
        result = urlparse(url)
        return all([result.scheme in ('http', 'https'), result.netloc])
    except Exception:
        return False


# yt-dlp extract info (blocking)
def extract_info(url: str, extra_opts: Optional[dict] = None) -> Dict[str, Any]:
    """Extract video info from URL with validation and better error handling."""
    if not is_valid_url(url):
        raise ValueError(f"Invalid URL: {url}")
    
    opts = {"quiet": True, "no_warnings": True}
    if extra_opts:
        opts.update(extra_opts)
    
    try:
        with yt_dlp.YoutubeDL(opts) as ydl:
            return ydl.extract_info(url, download=False)
    except yt_dlp.utils.DownloadError as e:
        error_msg = str(e).lower()
        if "no suitable formats" in error_msg:
            raise ValueError("No suitable formats found - Video may be restricted, deleted, or not downloadable from this platform.")
        elif "not available" in error_msg or "not available in your country" in error_msg:
            raise ValueError("Video is geo-blocked or not available in your region.")
        elif "private" in error_msg:
            raise ValueError("This video is private or requires authentication.")
        elif "age restricted" in error_msg or "age-restricted" in error_msg:
            raise ValueError("This is an age-restricted video and cannot be downloaded.")
        else:
            raise ValueError(f"Download error: {e}")
    except Exception as e:
        error_msg = str(e).lower()
        if "no formats" in error_msg or "no suitable" in error_msg:
            raise ValueError("No suitable formats found - Video may be restricted or not downloadable.")
        elif "unable to download" in error_msg:
            raise ValueError("Unable to download - Please check the URL and try again.")
        else:
            raise ValueError(f"Error extracting info: {e}")


def estimate_size(f: dict, duration: Optional[float]) -> Optional[int]:
    s = f.get("filesize") or f.get("filesize_approx")
    if s:
        try:
            return int(s)
        except Exception:
            pass
    tbr = f.get("tbr")  # kilobits/sec
    if tbr and duration:
        try:
            bytes_per_sec = float(tbr) * 1000.0 / 8.0
            return int(bytes_per_sec * float(duration))
        except Exception:
            return None
    return None


# Blocking download using yt-dlp; uses provided outtmpl (with .%(ext)s)
def ytdlp_download_to(outtmpl: str, url: str, format_id: Optional[str], progress_hook=None, download_type: str = "video", target_codec: Optional[str] = None) -> Tuple[Optional[str], Dict[str, Any]]:
    # FFmpeg path for audio conversion
    FFMPEG_PATH = r"C:\ffmpeg\ffmpeg-2025-09-15-git-16b8a7805b-full_build\bin\ffmpeg.exe"
    
    # Determine format string based on download type
    if download_type == "audio":
        # For audio: try multiple format options to find best audio
        # Priority: bestaudio, then try other audio formats, then fallback to best
        if format_id and format_id != "best":
            format_str = format_id  # Use specific audio format like bestaudio, m4a, etc
        else:
            format_str = "bestaudio/best"  # Will get best audio-only OR best overall if no audio-only
    else:
        # For video: if a specific format is selected and it doesn't have audio, append best audio
        if format_id and format_id != "best":
            format_str = f"{format_id}+bestaudio/best"
        else:
            format_str = format_id or "bestvideo+bestaudio/best"

    # Prepare ydl options
    ydl_opts = {
        "outtmpl": outtmpl,
        "format": format_str,
        "noplaylist": True,
        "quiet": True,
        "no_warnings": True,
        "socket_timeout": 30,
    }

    # If target codec specified (mp3/opus/wav/ogg/aac/flac), add postprocessor to extract audio
    if target_codec and target_codec.lower() in ("mp3", "opus", "wav", "ogg", "aac", "flac"):
        ydl_opts["ffmpeg_location"] = FFMPEG_PATH
        ydl_opts["postprocessors"] = [{
            "key": "FFmpegExtractAudio",
            "preferredcodec": target_codec.lower(),
            "preferredquality": "192",
        }]
    else:
        # Default merge format based on download_type
        if download_type == "audio":
            # For audio, prefer m4a but accept any audio format
            ydl_opts["merge_output_format"] = "m4a"
            ydl_opts["prefer_ffmpeg"] = True
            ydl_opts["audio_format"] = "m4a"
        else:
            ydl_opts["merge_output_format"] = "mp4"

    if progress_hook:
        ydl_opts["progress_hooks"] = [progress_hook]
    
    try:
        with yt_dlp.YoutubeDL(ydl_opts) as ydl:
            info = ydl.extract_info(url, download=True)
            # Try find actual file path
            try:
                filename = ydl.prepare_filename(info)
            except Exception:
                filename = None
            # Try common extensions
            if filename:
                base = os.path.splitext(filename)[0]
                for ext in (".mp4", ".mkv", ".webm", ".mp3", ".m4a", ".ogg", ".opus", ".wav", ".flac", ".aac"):
                    candidate = base + ext
                    if os.path.exists(candidate):
                        return candidate, info
            # fallback: look for any file in outtmpl dir
            dirpath = os.path.dirname(outtmpl) or "."
            if os.path.exists(dirpath):
                for fname in os.listdir(dirpath):
                    full = os.path.join(dirpath, fname)
                    if os.path.isfile(full):
                        return full, info
    except yt_dlp.utils.DownloadError as e:
        error_msg = str(e).lower()
        logger.error(f"yt-dlp DownloadError for {url}: {e}")
        
        # Specific error handling
        if "no suitable formats" in error_msg or "no formats" in error_msg:
            # Try one more time with different format string
            if download_type == "audio":
                logger.info("No audio formats found, trying alternative formats...")
                try:
                    ydl_opts["format"] = "best"
                    with yt_dlp.YoutubeDL(ydl_opts) as ydl:
                        info = ydl.extract_info(url, download=True)
                        try:
                            filename = ydl.prepare_filename(info)
                        except:
                            filename = None
                        if filename:
                            base = os.path.splitext(filename)[0]
                            for ext in (".mp4", ".mkv", ".webm", ".mp3", ".m4a", ".ogg", ".opus", ".wav", ".flac", ".aac"):
                                candidate = base + ext
                                if os.path.exists(candidate):
                                    return candidate, info
                        dirpath = os.path.dirname(outtmpl) or "."
                        if os.path.exists(dirpath):
                            for fname in os.listdir(dirpath):
                                full = os.path.join(dirpath, fname)
                                if os.path.isfile(full):
                                    return full, info
                except Exception as e2:
                    logger.error(f"Fallback download also failed: {e2}")
        return None, {}
    except Exception as e:
        logger.error(f"yt-dlp error for {url}: {e}")
        # Try with alternative format if bestaudio fails
        if download_type == "audio":
            logger.info("Retrying audio download with fallback format...")
            try:
                ydl_opts["format"] = "best"  # Last resort
                with yt_dlp.YoutubeDL(ydl_opts) as ydl:
                    info = ydl.extract_info(url, download=True)
                    try:
                        filename = ydl.prepare_filename(info)
                    except:
                        filename = None
                    if filename:
                        base = os.path.splitext(filename)[0]
                        for ext in (".mp4", ".mkv", ".webm", ".mp3", ".m4a", ".ogg", ".opus", ".wav", ".flac", ".aac"):
                            candidate = base + ext
                            if os.path.exists(candidate):
                                return candidate, info
                    dirpath = os.path.dirname(outtmpl) or "."
                    if os.path.exists(dirpath):
                        for fname in os.listdir(dirpath):
                            full = os.path.join(dirpath, fname)
                            if os.path.isfile(full):
                                return full, info
            except Exception as e2:
                logger.error(f"Fallback audio download also failed: {e2}")
    
    return None, {}


# ---------------- Queue worker per user ----------------

async def ensure_user_queue(user_id: int, application: Application):
    if user_id not in user_queues:
        q = asyncio.Queue()
        user_queues[user_id] = q
        # start worker
        user_workers[user_id] = asyncio.create_task(user_worker(user_id, application))
    return user_queues[user_id]


async def user_worker(user_id: int, app: Application):
    q = user_queues[user_id]
    while True:
        try:
            task = await q.get()  # dict: {type, url, format_id, filename_hint, chat_id, token_payload}
            logger.info(f"User {user_id} - processing task {task.get('type')} {task.get('format_id')}")
            try:
                await process_task(task, app)
            except Exception as e:
                logger.exception("Error processing download task")
                # Send user-friendly error (if chat_id available)
                chat_id = task.get("chat_id")
                if chat_id:
                    try:
                        await app.bot.send_message(chat_id=chat_id, text="❌ Something went wrong while processing your download. Try again later.")
                    except Exception:
                        pass
            finally:
                q.task_done()
        except asyncio.CancelledError:
            logger.info(f"user_worker {user_id} cancelled")
            break
        except Exception:
            logger.exception("user_worker loop error")
            await asyncio.sleep(1)


# ---------------- Core task processing (download + send) ----------------

async def process_task(task: Dict[str, Any], app: Application):
    """
    task: {
      'type': 'video'|'audio'|'shorts',
      'url': url,
      'format_id': format_id,
      'chat_id': chat_id,
      'filename_hint': 'name',
      'payload_note': note (for extension),
    }
    """
    chat_id = task.get("chat_id")
    user_id = task.get("user_id")
    url = task.get("url")
    fmt = task.get("format_id")
    filename_hint = task.get("filename_hint") or "ytfile"
    payload_note = task.get("payload_note") or ""
    download_type = task.get("download_type") or "video"
    
    # Send initial progress message
    progress_msg = await app.bot.send_message(chat_id=chat_id, text=f"⬇️ Starting download for `{filename_hint}`...", parse_mode=None)
    await store_message(user_id, progress_msg.message_id)

    last_update = 0

    # progress hook will run in blocking thread; it must communicate via closure and schedule edits on event loop
    state = {
        "downloaded": 0,
        "total": None,
        "speed": None,
        "eta": None,
        "percent": None,
        "status": "starting"
    }

    def progress_hook(d):
        # d is dict from yt-dlp with keys: status, downloaded_bytes, total_bytes, speed, eta, filename
        try:
            status = d.get("status")
            if status == "downloading":
                state["status"] = "downloading"
                state["downloaded"] = d.get("downloaded_bytes") or 0
                state["total"] = d.get("total_bytes") or d.get("total_bytes_estimate")
                state["speed"] = d.get("speed") or d.get("fragment_download_speed")
                state["eta"] = d.get("eta")
                if state["total"] and state["total"] > 0:
                    state["percent"] = int(state["downloaded"] / state["total"] * 100)
                else:
                    state["percent"] = None
                # throttle edits - schedule an edit only if at least PROGRESS_UPDATE_INTERVAL seconds passed
                nonlocal last_update
                now = time.time()
                if now - last_update >= PROGRESS_UPDATE_INTERVAL:
                    last_update = now
                    # schedule coroutine to edit message
                    try:
                        asyncio.get_event_loop().create_task(edit_progress_message(app, progress_msg.chat_id, progress_msg.message_id, state, filename_hint))
                    except Exception:
                        pass
            elif status == "finished":
                state["status"] = "finished"
                # schedule immediate edit
                try:
                    asyncio.get_event_loop().create_task(edit_progress_message(app, progress_msg.chat_id, progress_msg.message_id, state, filename_hint))
                except Exception:
                    pass
        except Exception:
            logger.exception("progress_hook error")

    # Prepare tmp dir and outtmpl
    tmpdir = tempfile.mkdtemp(prefix="ytbot_")
    safe_name = "".join(c if c.isalnum() or c in " -_" else "_" for c in filename_hint)[:120]
    outtmpl = os.path.join(tmpdir, safe_name + ".%(ext)s")

    file_path = None
    try:
        # Check if cached file exists for this URL + format combination
        cached_file = await run_blocking(get_cached_file, url, fmt, task.get("target_codec"))
        if cached_file:
            logger.info(f"Found cached file for {url} with format {fmt}")
            file_path = cached_file
            info = {}
            # Delete progress message and skip to upload
            try:
                await app.bot.delete_message(chat_id=progress_msg.chat_id, message_id=progress_msg.message_id)
            except Exception:
                pass
        else:
            # Run blocking download in threadpool
            file_path, info = await run_blocking(ytdlp_download_to, outtmpl, url, fmt, progress_hook, download_type, task.get("target_codec"))
            # Final progress edit
            await edit_progress_message(app, progress_msg.chat_id, progress_msg.message_id, state, filename_hint)

        if not file_path or not os.path.exists(file_path):
            msg = await app.bot.send_message(chat_id=chat_id, text="❌ Download failed or file missing after yt-dlp.")
            await store_message(user_id, msg.message_id)
            return

        size_bytes = os.path.getsize(file_path)
        size_mb = size_bytes / 1024 / 1024
        
        # Check if file is too large to send via Telegram (2GB limit)
        if size_mb > MAX_FILE_MB:
            msg = await app.bot.send_message(chat_id=chat_id, text=f"❌ The downloaded file is too large to send ({size_mb:.1f} MB). Try a lower quality.")
            await store_message(user_id, msg.message_id)
            return

        # Send file (audio vs video based on extension)
        ext = os.path.splitext(file_path)[1].lower().lstrip(".")
        
        # Telegram's file upload limit is 2GB
        UPLOAD_LIMIT_MB = 2048
        if size_mb > UPLOAD_LIMIT_MB:
            msg = await app.bot.send_message(chat_id=chat_id, text=f"✅ Download complete! ({human_size(size_bytes)})\n\n⚠️ File is {size_mb:.0f}MB - exceeds Telegram limit. Try a lower quality.")
            await store_message(user_id, msg.message_id)
            # Update user stats
            if user_id:
                if user_id not in user_stats:
                    user_stats[user_id] = {"chat_id": chat_id, "videos": 0, "audios": 0, "shorts": 0}
                if download_type == "audio":
                    user_stats[user_id]["audios"] += 1
                elif download_type == "shorts":
                    user_stats[user_id]["shorts"] += 1
                else:
                    user_stats[user_id]["videos"] += 1
                increment_daily_downloads(user_id)
                add_to_history(user_id, url, filename_hint, download_type)
            return
        
        sending_msg = await app.bot.send_message(chat_id=chat_id, text=f"⬆️ Uploading {human_size(size_bytes)}. Please wait...")
        await store_message(user_id, sending_msg.message_id)
        
        try:
            # Use upload function with 10-minute timeout and progress message
            await send_file_with_retry(app, chat_id, file_path, download_type, progress_msg_id=sending_msg.message_id, timeout_seconds=600)
            
            # Upload successful!
            # Cache the file for future downloads (with format_id for quality tracking)
            try:
                cache_file(url, file_path, fmt, task.get("target_codec"))
            except Exception:
                pass  # Caching failed but download succeeded
            
            msg = await app.bot.send_message(chat_id=chat_id, text=f"✅ Download & upload complete! ({human_size(size_bytes)})\n📊 Today: {get_daily_downloads(user_id) + 1}/{DAILY_LIMIT} downloads")
            await store_message(user_id, msg.message_id)
            
            # Update user stats
            if user_id:
                if user_id not in user_stats:
                    user_stats[user_id] = {"chat_id": chat_id, "videos": 0, "audios": 0, "shorts": 0}
                if download_type == "audio":
                    user_stats[user_id]["audios"] += 1
                elif download_type == "shorts":
                    user_stats[user_id]["shorts"] += 1
                else:
                    user_stats[user_id]["videos"] += 1
                increment_daily_downloads(user_id)
                add_to_history(user_id, url, filename_hint, download_type)
                
        except Exception as e:
            logger.exception("send file failed")
            # Show error immediately after 10-minute timeout
            error_msg = await app.bot.send_message(chat_id=chat_id, text=f"❌ Upload failed after 10 minutes. Your file was downloaded but could not be sent to Telegram. Try again later or select a smaller file.")
            await store_message(user_id, error_msg.message_id)
            
            # Still count the download regardless of upload failure
            if user_id:
                if user_id not in user_stats:
                    user_stats[user_id] = {"chat_id": chat_id, "videos": 0, "audios": 0, "shorts": 0}
                if download_type == "audio":
                    user_stats[user_id]["audios"] += 1
                elif download_type == "shorts":
                    user_stats[user_id]["shorts"] += 1
                else:
                    user_stats[user_id]["videos"] += 1
                increment_daily_downloads(user_id)
                add_to_history(user_id, url, filename_hint, download_type)
    except Exception as e:
        logger.exception("download error")
        # Friendly error messages
        user_msg = friendly_error_message(e)
        await app.bot.send_message(chat_id=chat_id, text=f"❌ {user_msg}")
    finally:
        # cleanup
        try:
            shutil.rmtree(tmpdir)
        except Exception:
            pass
        # delete the progress message if still there (best-effort)
        try:
            await app.bot.delete_message(chat_id=progress_msg.chat_id, message_id=progress_msg.message_id)
        except Exception:
            pass


async def edit_progress_message(app: Application, chat_id: int, message_id: int, state: dict, filename_hint: str):
    """
    Compose a friendly progress message from state and edit the message.
    Shows: percentage, downloaded/total, speed, ETA
    """
    try:
        status = state.get("status", "starting")
        downloaded = state.get("downloaded") or 0
        total = state.get("total")
        speed = state.get("speed")
        eta = state.get("eta")
        percent = state.get("percent")

        if status == "downloading":
            # Build progress bar
            bar_length = 20
            if percent:
                filled = int(bar_length * percent / 100)
                bar = "█" * filled + "░" * (bar_length - filled)
                progress_bar = f"[{bar}] {percent}%"
            else:
                progress_bar = "Downloading..."
            
            text = f"⬇️ {progress_bar}\n"
            text += f"📊 {human_size(downloaded)}"
            if total:
                text += f" / {human_size(total)}"
            if speed:
                text += f"\n⚡ Speed: {human_speed(speed)}"
            if eta is not None:
                text += f"\n⏱️ ETA: {human_eta(eta)}"
        elif status == "finished":
            text = "✅ Download finished. Processing..."
        else:
            text = "⬇️ Preparing download..."
        # edit message (best-effort)
        try:
            await app.bot.edit_message_text(chat_id=chat_id, message_id=message_id, text=text)
        except Exception:
            # sometimes message was deleted or can't edit; ignore
            pass
    except Exception:
        logger.exception("edit_progress_message failed")


async def delete_old_messages(app: Application, user_id: int, chat_id: int, except_msg_id: int = None):
    """Delete old messages from chat history to keep it clean."""
    if user_id not in message_history:
        return
    
    msg_ids = message_history[user_id]
    for msg_id in msg_ids:
        if except_msg_id and msg_id == except_msg_id:
            continue
        try:
            await app.bot.delete_message(chat_id=chat_id, message_id=msg_id)
        except Exception:
            pass  # Message already deleted or permission denied
    
    # Clear history
    message_history[user_id] = []


async def store_message(user_id: int, message_id: int):
    """Store message ID for later cleanup."""
    if user_id not in message_history:
        message_history[user_id] = []
    message_history[user_id].append(message_id)


def friendly_error_message(exc: Exception) -> str:
    """
    Map common exceptions into friendly messages for users.
    """
    msg = str(exc)
    # Common yt-dlp network or extractor errors — keep simple messages
    low = msg.lower()
    if "unable to download" in low or "http error" in low or "network" in low:
        return "Network or download error occurred. Try again or check the URL."
    if "unsupported url" in low or "unable to extract" in low or "no video information" in low:
        return "Could not extract video info from this URL. Check the link and try a YouTube/watch URL."
    if "ffmpeg" in low:
        return "Server error during processing (ffmpeg). Try a different format."
    # default fallback (short)
    return "An unexpected error occurred while processing. Try again later."


# ---------------- Command & message handlers (incoming) ----------------

async def start_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text("Hi — send /video, /audio or /shorts to start. Each selection will be queued and downloaded sequentially.")


async def youtube_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show YouTube Terms & Conditions and save acceptance to DB."""
    user_id = update.effective_user.id
    
    terms_text = """📋 **YOUTUBE & CONTENT DOWNLOAD TERMS & CONDITIONS**

By using this bot, you agree to:

1️⃣ **Respect Copyright Laws**
   • Only download content you have permission to download
   • Do not distribute copyrighted material without authorization
   • YouTube videos are for personal use only unless licensed

2️⃣ **YouTube Terms of Service**
   • Follow YouTube's Terms of Service
   • Do not violate any platform's content policies
   • Respect creators' intellectual property rights

3️⃣ **Legal Compliance**
   • Use downloaded content only for personal, non-commercial purposes
   • Do not bypass any content protection measures
   • Follow all applicable laws in your jurisdiction

4️⃣ **Bot Usage**
   • Daily limit: 20 downloads per user
   • No commercial use without proper licensing
   • Bot admin is not responsible for user actions

5️⃣ **Content Creators**
   • Support content creators by watching on official platforms
   • Respect DMCA takedown notices
   • Do not re-upload downloaded content

⚠️ **Disclaimer:**
The bot creator assumes no responsibility for misuse. Users are solely responsible for ensuring their use complies with all applicable laws and platform terms.

✅ By using this bot, you acknowledge you have read and agree to these terms."""
    
    await update.message.reply_text(terms_text, parse_mode="Markdown")
    
    # Save that user has seen the terms
    db = load_db()
    user_key = str(user_id)
    if user_key not in db:
        db[user_key] = {"daily_count": 0, "last_download_date": "", "history": []}
    
    db[user_key]["terms_accepted"] = True
    db[user_key]["terms_accepted_date"] = datetime.now().isoformat()
    save_db(db)


async def help_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show help message with all commands."""
    help_text = """🎬 **VIDEO DOWNLOADER BOT - HELP**

**📥 Download Commands:**
• /video - Download video (MP4/WebM best quality)
• /audio - Download audio only
• /shorts - Download shorts (≤720p)

**📊 Stats & History:**
• /stats - View your download statistics
• /history - View last 10 downloads
• /status - Check queue status

**📋 Terms & Conditions:**
• /youtube - View YouTube T&C and save acceptance

**⚙️ Admin Commands:**
• /ban <user_id> - Ban a user
• /unban <user_id> - Unban a user
• /TU - Total users & new users breakdown

**❌ Other:**
• /cancelall - Cancel all queued downloads

**📋 Limits & Features:**
• Daily limit: 20 downloads per user
• Max file: 2GB upload to Telegram
• Cache: Same videos reuse cached file
• Queue: Sequential downloads per user

**How to use:**
1. Send /video, /audio, or /shorts
2. Paste the video link
3. Select quality from WebM/MP4 page
4. Watch progress & download!"""
    
    await update.message.reply_text(help_text, parse_mode="Markdown")


async def history_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show user's download history."""
    user_id = update.effective_user.id
    db = load_db()
    user_key = str(user_id)
    
    if user_key not in db or not db[user_key].get("history"):
        await update.message.reply_text("No download history yet!")
        return
    
    history = db[user_key]["history"]
    text = "📜 **Your Download History (Last 10):**\n\n"
    
    for idx, item in enumerate(history, 1):
        title = item.get("title", "Unknown")[:30]
        dtype = item.get("type", "video")
        time_str = item.get("timestamp", "")[:10]
        text += f"{idx}. {dtype.upper()} - {title}\n   Date: {time_str}\n\n"
    
    await update.message.reply_text(text, parse_mode="Markdown")


async def video_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    pending_state[update.effective_user.id] = {"type": "video"}
    await update.message.reply_text("Send the video link (YouTube or supported).")


async def audio_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    pending_state[update.effective_user.id] = {"type": "audio"}
    await update.message.reply_text("Send the link (YouTube or supported).")


async def shorts_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    pending_state[update.effective_user.id] = {"type": "shorts"}
    await update.message.reply_text("Send the Shorts link (video height ≤ 720 will be shown).")


async def show_format_page_v2(message, webm_options: list, mp4_options: list, url: str, page: int, mode: str):
    """Display a page of format options - separate WebM and MP4 pages."""
    cleanup_tokens()
    
    if mode == "webm":
        options = webm_options
        title = "📹 WebM Formats (Page 1)"
        other_mode = "mp4"
        other_text = "MP4 ▶"
    else:
        options = mp4_options
        title = "🎬 MP4 Formats (Page 2)"
        other_mode = "webm"
        other_text = "◀ WebM"
    
    keyboard = []
    
    # Add format buttons
    for fmt_id, label, est, ext, note, height in options:
        if est and (est / 1024 / 1024) > MAX_FILE_MB:
            keyboard.append([InlineKeyboardButton(f"🚫 {label[:50]}", callback_data="TOO_LARGE")])
        else:
            token = make_token("sel", fmt_id or "best", url, est, ext, note)
            keyboard.append([InlineKeyboardButton(label[:60], callback_data=f"CB|{token}")])
    
    # Add navigation buttons
    nav_buttons = []
    nav_buttons.append(InlineKeyboardButton(other_text, callback_data=f"SWITCHMODE|{other_mode}"))
    keyboard.append(nav_buttons)
    
    text = f"{title}\n\nSelect quality to download:"
    await message.edit_text(text, reply_markup=InlineKeyboardMarkup(keyboard))


async def show_format_page(message, options: List[Tuple[str, str, Optional[int], str, str]], url: str, page: int):
    """Display a page of format options (5 per page)."""
    ITEMS_PER_PAGE = 5
    total_pages = (len(options) + ITEMS_PER_PAGE - 1) // ITEMS_PER_PAGE
    page = max(0, min(page, total_pages - 1))
    
    start_idx = page * ITEMS_PER_PAGE
    end_idx = start_idx + ITEMS_PER_PAGE
    page_options = options[start_idx:end_idx]
    
    cleanup_tokens()
    keyboard = []
    
    # Add format buttons
    for fmt_id, label, est, ext, note in page_options:
        if est and (est / 1024 / 1024) > MAX_FILE_MB:
            keyboard.append([InlineKeyboardButton(f"🚫 TOO LARGE - {label[:40]}", callback_data="TOO_LARGE")])
        else:
            token = make_token("sel", fmt_id or "best", url, est, ext, note)
            keyboard.append([InlineKeyboardButton(label[:50], callback_data=f"CB|{token}")])
    
    # Add pagination buttons
    nav_buttons = []
    if page > 0:
        nav_buttons.append(InlineKeyboardButton("◀ Previous", callback_data=f"PAGE|{page-1}"))
    nav_buttons.append(InlineKeyboardButton(f"{page+1}/{total_pages}", callback_data="PAGEINFO"))
    if page < total_pages - 1:
        nav_buttons.append(InlineKeyboardButton("Next ▶", callback_data=f"PAGE|{page+1}"))
    
    if nav_buttons:
        keyboard.append(nav_buttons)
    
    text = f"Found {len(options)} formats. Page {page+1}/{total_pages}. Select one to queue for download:"
    await message.edit_text(text, reply_markup=InlineKeyboardMarkup(keyboard))


async def text_message_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user_id = update.effective_user.id
    chat_id = update.effective_chat.id
    
    # Delete old messages to keep chat clean
    await delete_old_messages(context.application, user_id, chat_id)
    
    # Store current message for cleanup
    await store_message(user_id, update.message.message_id)
    
    # Check if user is banned
    if user_id in banned_users:
        msg = await update.message.reply_text("❌ You have been banned from using this bot.")
        await store_message(user_id, msg.message_id)
        return
    
    # Check daily download limit (skip if user is in unlimited list)
    if user_id not in unlimited_users:
        daily_count = get_daily_downloads(user_id)
        if daily_count >= DAILY_LIMIT:
            msg = await update.message.reply_text(f"⛔ Daily limit reached! ({daily_count}/{DAILY_LIMIT})\nYour limit resets tomorrow.")
            await store_message(user_id, msg.message_id)
            return
    
    if user_id not in pending_state:
        # ignore casual text
        return
    user_state = pending_state.pop(user_id)
    mode = user_state.get("type")  # 'video'|'audio'|'shorts'
    url = update.message.text.strip()

    # Note: Cache check happens after user selects format (in process_task)
    # because we need format_id to check quality-specific cache

    # Inform user
    info_msg = await update.message.reply_text("🔎 Fetching available formats — please wait...")
    await store_message(user_id, info_msg.message_id)

    # Extract info via blocking function
    try:
        info = await run_blocking(extract_info, url, {"noplaylist": True})
    except ValueError as e:
        error_msg = str(e)
        logger.warning(f"Extract info error: {error_msg}")
        await info_msg.edit_text(f"❌ {error_msg}\n\nTry a different URL or check if it's a valid video link.")
        return
    except Exception as e:
        logger.exception("extract_info failed")
        error_str = str(e).lower()
        if "no suitable formats" in error_str or "no formats" in error_str:
            await info_msg.edit_text("❌ No suitable formats found!\n\nPossible reasons:\n• Video is geo-blocked\n• Video is private\n• Video is age-restricted\n• Platform not supported\n\nTry a different video link.")
        else:
            await info_msg.edit_text(f"❌ Could not fetch video info.\n\nError: {error_str[:100]}\n\nCheck the link and try again.")
        return

    # Check for restricted content keywords
    title = info.get("title", "").lower()
    
    if any(keyword in title for keyword in restricted_keywords):
        await info_msg.edit_text("⛔ **Content Restricted**\n\nThis content contains restricted material and cannot be downloaded using this bot. Please follow community guidelines.")
        return

    duration = info.get("duration")
    formats = info.get("formats") or []
    options: List[Tuple[str, str, Optional[int], str, str]] = []  # (format_id,label,est,ext,note)

    if mode == "video" or mode == "shorts":
        # Find best audio format for combining with video
        best_audio = None
        for f in formats:
            if f.get("vcodec") == "none" and f.get("acodec") and f.get("acodec") != "none":
                if best_audio is None or (f.get("abr") or 0) > (best_audio.get("abr") or 0):
                    best_audio = f
        
        best_audio_size = estimate_size(best_audio, duration) if best_audio else 0
        
        for f in formats:
            if f.get("vcodec") == "none":
                continue
            # Only include MP4 and WebM formats
            ext = f.get("ext") or ""
            if ext.lower() not in ("mp4", "m4a", "webm"):
                continue
            
            height = f.get("height")
            # if shorts mode, limit height <=720
            if mode == "shorts" and height and height > 720:
                continue
            
            # Estimate combined video + audio size
            video_size = estimate_size(f, duration) or 0
            combined_size = video_size + best_audio_size
            
            note = f.get("format_note") or f.get("format") or ""
            label = f"{note} {height or ''}p - {ext} - {human_size(combined_size)}"
            options.append((f.get("format_id"), label, combined_size, ext, note, height or 0))
        
        # Sort by height (descending)
        options = sorted(options, key=lambda x: x[5], reverse=True)
        
        # Separate into WebM and MP4
        webm_options = [opt for opt in options if opt[3].lower() == "webm"]
        mp4_options = [opt for opt in options if opt[3].lower() == "mp4"]
        
        # Store both on pending_state with page tracking
        user_id = update.effective_user.id
        video_title = info.get("title", "video")
        channel_name = info.get("uploader") or info.get("channel") or "unknown"
        pending_state[user_id] = {
            "type": "format_selection",
            "download_mode": mode,  # Preserve original mode (video/shorts)
            "webm_options": webm_options,
            "mp4_options": mp4_options,
            "url": url,
            "page": 0,
            "chat_id": update.effective_chat.id,
            "msg_id": info_msg.message_id,
            "format_mode": "webm",  # Start with WebM
            "video_title": video_title,
            "channel_name": channel_name,
        }
        
        if not webm_options and not mp4_options:
            await info_msg.edit_text("No suitable formats were found for this link.")
            return
        
        # Show first page (WebM)
        await show_format_page_v2(info_msg, webm_options, mp4_options, url, 0, "webm")
    else:  # audio
        for f in formats:
            # Must have audio codec
            acodec = f.get("acodec")
            if not acodec or acodec == "none":
                continue
            
            vcodec = f.get("vcodec")
            ext = f.get("ext") or ""
            
            # SKIP any format that has VIDEO codec - only want PURE audio
            if vcodec and vcodec != "none":
                continue
            
            # Skip specific video containers
            if ext.lower() in ("mkv", "avi", "mov", "mp4"):
                continue
            
            est = estimate_size(f, duration)
            
            # Get bitrate - prefer ABR (audio-specific), fallback to TBR
            bitrate = 0
            abr = f.get("abr")
            tbr = f.get("tbr")
            
            if abr:
                bitrate = abr
            elif tbr:
                bitrate = tbr
            
            if bitrate:
                bitrate_label = f"{int(bitrate)}kbps"
            else:
                bitrate_label = "unknown"
            
            # Format label with bitrate, container, and size
            label = f"{bitrate_label} - {ext.upper()} - {human_size(est)}"
            options.append((f.get("format_id"), label, est, ext, "audio", bitrate or 0))
        
        # Sort by bitrate (descending) - highest quality first
        options = sorted(options, key=lambda x: x[5], reverse=True)
        
        # Remove bitrate from tuple before storing (keep first 5 elements)
        options = [(o[0], o[1], o[2], o[3], o[4]) for o in options]

        # Add synthetic conversion options (bestaudio + ffmpeg conversion)
        if options:
            # Use top candidate est as baseline for size estimate
            top_est = options[0][2] or 0
            # Add MP3 and OPUS conversion options
            # Format tuples: (format_id, label, est, ext, note)
            options.append(("bestaudio", f"Convert to MP3 - {human_size(top_est)} (via FFmpeg)", top_est, "mp3", "audio"))
            options.append(("bestaudio", f"Convert to OPUS - {human_size(top_est)} (via FFmpeg)", top_est, "opus", "audio"))
        
        if not options:
            await info_msg.edit_text("No suitable formats were found for this link.")
            return

        cleanup_tokens()
        
        # Store options and current page in pending_state for pagination
        user_id = update.effective_user.id
        video_title = info.get("title", "audio")
        channel_name = info.get("uploader") or info.get("channel") or "unknown"
        pending_state[user_id] = {
            "type": "format_selection",
            "download_mode": mode,  # Preserve original mode (audio)
            "options": options,
            "url": url,
            "page": 0,
            "chat_id": update.effective_chat.id,
            "msg_id": info_msg.message_id,
            "video_title": video_title,
            "channel_name": channel_name,
        }
        
        # Show first page
        await show_format_page(info_msg, options, url, 0)



async def callback_selection_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()
    data = query.data or ""
    
    user_id = query.from_user.id
    chat_id = query.message.chat_id
    
    # Check if user is banned
    if user_id in banned_users:
        msg = await query.message.reply_text("❌ You have been banned from using this bot.")
        await store_message(user_id, msg.message_id)
        return
    
    user_state = pending_state.get(user_id, {})
    
    # Handle mode switch (WebM <-> MP4)
    if data.startswith("SWITCHMODE|"):
        if user_state.get("type") != "format_selection":
            await query.message.reply_text("Selection expired. Please try /video or /audio again.")
            return
        new_mode = data.split("|")[1]
        webm_options = user_state.get("webm_options", [])
        mp4_options = user_state.get("mp4_options", [])
        url = user_state.get("url", "")
        
        if (new_mode == "webm" and not webm_options) or (new_mode == "mp4" and not mp4_options):
            await query.answer("No formats available in that category", show_alert=True)
            return
        
        user_state["format_mode"] = new_mode
        await show_format_page_v2(query.message, webm_options, mp4_options, url, 0, new_mode)
        return
    
    # Handle pagination
    if data.startswith("PAGE|"):
        if user_state.get("type") != "format_selection":
            await query.message.reply_text("Selection expired. Please try /video or /audio again.")
            return
        page = int(data.split("|")[1])
        options = user_state.get("options", [])
        url = user_state.get("url", "")
        await show_format_page(query.message, options, url, page)
        # Update stored page
        user_state["page"] = page
        return
    
    if data == "PAGEINFO":
        await query.answer("Navigation buttons", show_alert=False)
        return
    
    if data == "TOO_LARGE":
        await query.message.reply_text("🚫 This format is estimated to be larger than 2GB and won't be allowed.")
        return
    
    if not data.startswith("CB|"):
        await query.message.reply_text("Selection expired or invalid. Please try /video or /audio again.")
        return

    token = data.split("|", 1)[1]
    payload = lookup_token(token)
    if not payload:
        await query.message.reply_text("Selection expired. Please request formats again.")
        return

    # NOW delete old messages - after user actually selects a format
    await delete_old_messages(context.application, user_id, chat_id)

    tag, fmt_id, url, est_bytes, ext, note = payload
    user_id = query.from_user.id
    chat_id = query.message.chat_id

    # Direct download - no filename prompt
    await query.message.reply_text("✅ Starting download...")
    
    # Get download type from the preserved download_mode
    download_type = user_state.get("download_mode", "video")
    
    # Prepare task and enqueue directly
    await ensure_user_queue(user_id, context.application)
    # Determine if this selection is a conversion target (mp3/opus/etc)
    conv_exts = {"mp3", "opus", "wav", "ogg", "aac", "flac"}
    target_codec = ext if ext and ext.lower() in conv_exts else None
    
    # Create filename with channel name and video title
    video_title = user_state.get("video_title", "video")
    channel_name = user_state.get("channel_name", "unknown")
    filename_hint = f"{channel_name} - {video_title}"

    task = {
        "type": "download",
        "mode": "video_or_audio",
        "url": url,
        "format_id": fmt_id,
        "filename_hint": filename_hint,
        "chat_id": chat_id,
        "payload_note": note,
        "user_id": user_id,
        "download_type": download_type,
        "target_codec": target_codec,
    }
    q = user_queues[user_id]
    await q.put(task)
    position = q.qsize()
    if position > 1:
        await query.message.reply_text(f"⏳ Position in queue: {position}")


async def filename_message_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user_id = update.effective_user.id
    if user_id not in pending_state:
        return
    state = pending_state.get(user_id)
    if state.get("type") != "await_filename":
        return
    text = update.message.text.strip()
    if not text:
        await update.message.reply_text("Invalid filename. Send a short name or 'default'.")
        return

    payload = state.get("download_payload")
    # Remove pending
    pending_state.pop(user_id, None)

    # If user asked default, we'll attempt to use yt-dlp info title when downloading (filename_hint = title)
    filename_hint = None if text.lower() == "default" else text

    # Prepare task and enqueue
    await ensure_user_queue(user_id, context.application)
    conv_exts = {"mp3", "opus", "wav", "ogg", "aac", "flac"}
    payload_ext = payload.get("ext")
    target_codec = payload_ext if payload_ext and payload_ext.lower() in conv_exts else None

    task = {
        "type": "download",
        "mode": "video_or_audio",
        "url": payload["url"],
        "format_id": payload["format_id"],
        "filename_hint": filename_hint or (payload.get("note") or "ytfile"),
        "chat_id": payload["chat_id"],
        "payload_note": payload.get("note"),
        "target_codec": target_codec,
    }
    q = user_queues[user_id]
    await q.put(task)
    position = q.qsize()
    await update.message.reply_text(f"✅ Added to your queue. Position: {position}. I'll download in order.")


# ---------------- Utility & Admin ----------------

async def status_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    # Show user's queue length
    user_id = update.effective_user.id
    q = user_queues.get(user_id)
    if not q:
        await update.message.reply_text("You have no pending downloads.")
    else:
        await update.message.reply_text(f"You have {q.qsize()} downloads in queue.")


async def stats_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show download statistics for the user."""
    user_id = update.effective_user.id
    stats = user_stats.get(user_id, {})
    
    videos = stats.get("videos", 0)
    audios = stats.get("audios", 0)
    shorts = stats.get("shorts", 0)
    total = videos + audios + shorts
    
    message = f"""📊 Your Download Statistics:
    
🎬 Videos: {videos}
🎵 Audios: {audios}
📹 Shorts: {shorts}
━━━━━━━━━━━━━━
Total: {total}"""
    
    await update.message.reply_text(message)


async def ban_user_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Ban a user (admin only)."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    if not context.args or len(context.args) < 1:
        await update.message.reply_text("Usage: /ban <user_id>")
        return
    
    try:
        user_id = int(context.args[0])
        banned_users.add(user_id)
        save_banned_users()  # Save to database
        await update.message.reply_text(f"✅ User {user_id} has been banned.")
    except ValueError:
        await update.message.reply_text("❌ Invalid user ID.")


async def unban_user_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Unban a user (admin only)."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    if not context.args or len(context.args) < 1:
        await update.message.reply_text("Usage: /unban <user_id>")
        return
    
    try:
        user_id = int(context.args[0])
        if user_id in banned_users:
            banned_users.discard(user_id)
            save_banned_users()  # Save to database
            await update.message.reply_text(f"✅ User {user_id} has been unbanned.")
        else:
            await update.message.reply_text(f"⚠️ User {user_id} was not banned.")
    except ValueError:
        await update.message.reply_text("❌ Invalid user ID.")


async def cancel_all_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user_id = update.effective_user.id
    q = user_queues.get(user_id)
    if q:
        # drain queue
        while not q.empty():
            try:
                q.get_nowait()
                q.task_done()
            except Exception:
                break
        await update.message.reply_text("All queued downloads cancelled.")
    else:
        await update.message.reply_text("You have no queued downloads.")


async def set_unlimited_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Give a user unlimited downloads (no daily limit) - admin only."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    if not context.args or len(context.args) < 1:
        await update.message.reply_text("Usage: /setunlimited <user_id>")
        return
    
    try:
        user_id = int(context.args[0])
        if user_id in unlimited_users:
            await update.message.reply_text(f"⚠️ User {user_id} already has unlimited downloads.")
            return
        unlimited_users.add(user_id)
        save_unlimited_users()
        await update.message.reply_text(f"✅ User {user_id} now has unlimited downloads (no daily limit).")
    except ValueError:
        await update.message.reply_text("❌ Invalid user ID.")


async def remove_unlimited_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Remove unlimited downloads from a user (re-apply daily limit) - admin only."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    if not context.args or len(context.args) < 1:
        await update.message.reply_text("Usage: /removeunlimited <user_id>")
        return
    
    try:
        user_id = int(context.args[0])
        if user_id not in unlimited_users:
            await update.message.reply_text(f"⚠️ User {user_id} doesn't have unlimited downloads.")
            return
        unlimited_users.discard(user_id)
        save_unlimited_users()
        await update.message.reply_text(f"✅ User {user_id} now has the daily limit re-applied.")
    except ValueError:
        await update.message.reply_text("❌ Invalid user ID.")


async def broadcast_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Broadcast message to all users (admin only)."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    if not context.args:
        await update.message.reply_text("Usage: /broadcast <message text>")
        return
    
    message = " ".join(context.args)
    db = load_db()
    
    sent_count = 0
    failed_count = 0
    
    for user_id_str, user_data in db.items():
        if user_id_str.startswith("_") or not isinstance(user_data, dict):
            continue
        
        try:
            user_id = int(user_id_str)
            await context.application.bot.send_message(chat_id=user_id, text=f"📢 **Broadcast Message:**\n\n{message}")
            sent_count += 1
        except Exception as e:
            logger.warning(f"Failed to send broadcast to {user_id}: {e}")
            failed_count += 1
    
    await update.message.reply_text(f"✅ Broadcast sent to {sent_count} users. Failed: {failed_count}")


async def addkey_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Add restricted keyword (admin only)."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    if not context.args:
        await update.message.reply_text("Usage: /addkey <keyword>")
        return
    
    keyword = " ".join(context.args).lower()
    db = load_db()
    
    if "_restricted_keywords" not in db:
        db["_restricted_keywords"] = []
    
    if keyword not in db["_restricted_keywords"]:
        db["_restricted_keywords"].append(keyword)
        save_db(db)
        await update.message.reply_text(f"✅ Keyword '{keyword}' added to restrictions.")
    else:
        await update.message.reply_text(f"⚠️ Keyword '{keyword}' already exists.")


async def delkey_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Delete restricted keyword (admin only)."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    if not context.args:
        await update.message.reply_text("Usage: /delkey <keyword>")
        return
    
    keyword = " ".join(context.args).lower()
    db = load_db()
    
    if "_restricted_keywords" in db and keyword in db["_restricted_keywords"]:
        db["_restricted_keywords"].remove(keyword)
        save_db(db)
        await update.message.reply_text(f"✅ Keyword '{keyword}' removed from restrictions.")
    else:
        await update.message.reply_text(f"⚠️ Keyword '{keyword}' not found.")


async def cleanup_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Delete all temporary files (admin only)."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    try:
        temp_dirs = [d for d in os.listdir(".") if d.startswith("ytbot_")]
        deleted_count = 0
        
        for temp_dir in temp_dirs:
            try:
                shutil.rmtree(temp_dir)
                deleted_count += 1
            except Exception as e:
                logger.warning(f"Failed to delete {temp_dir}: {e}")
        
        await update.message.reply_text(f"✅ Cleaned up {deleted_count} temporary directories.")
    except Exception as e:
        await update.message.reply_text(f"❌ Cleanup failed: {e}")


async def cache_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Delete all cached files (admin only)."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    try:
        if os.path.exists(CACHE_DIR):
            cache_files = os.listdir(CACHE_DIR)
            deleted_count = 0
            
            for cache_file in cache_files:
                try:
                    os.remove(os.path.join(CACHE_DIR, cache_file))
                    deleted_count += 1
                except Exception as e:
                    logger.warning(f"Failed to delete cache file {cache_file}: {e}")
            
            await update.message.reply_text(f"✅ Deleted {deleted_count} cached files. Cache size: {len(os.listdir(CACHE_DIR))} files remaining.")
        else:
            await update.message.reply_text("⚠️ Cache directory not found.")
    except Exception as e:
        await update.message.reply_text(f"❌ Cache deletion failed: {e}")


async def logs_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show latest error logs (admin only)."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    try:
        # Get recent log entries from logger
        # Since we're using basicConfig, we'll create a simple log file
        log_message = "📋 **Recent Activity:**\n\n"
        log_message += f"🟢 Bot Status: Running\n"
        log_message += f"👥 Active Users in Queue: {len(user_queues)}\n"
        log_message += f"📊 Total Users: {len([k for k in load_db().keys() if not k.startswith('_')])}\n"
        log_message += f"🚫 Banned Users: {len(banned_users)}\n"
        log_message += f"♾️ Unlimited Users: {len(unlimited_users)}\n"
        log_message += f"📦 Cached Files: {len(os.listdir(CACHE_DIR)) if os.path.exists(CACHE_DIR) else 0}\n"
        
        await update.message.reply_text(log_message, parse_mode="Markdown")
    except Exception as e:
        await update.message.reply_text(f"❌ Failed to get logs: {e}")


async def total_users_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show total users and new users breakdown by day (admin only)."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    db = load_db()
    
    if not db:
        await update.message.reply_text("📊 **USER STATISTICS**\n\nNo users yet!")
        return
    
    # Count only actual users (skip internal keys like _banned_users, _unlimited_users)
    actual_users = {k: v for k, v in db.items() if not k.startswith("_")}
    total_users = len(actual_users)
    
    # Group users by registration date (when they first appeared in DB or last_download_date)
    users_by_date = {}
    
    for user_id, user_data in actual_users.items():
        # Try to get the registration/first activity date
        if isinstance(user_data, dict):
            if user_data.get("terms_accepted_date"):
                date_str = user_data["terms_accepted_date"][:10]  # YYYY-MM-DD
            elif user_data.get("last_download_date"):
                date_str = user_data["last_download_date"]
            else:
                date_str = "unknown"
            
            if date_str not in users_by_date:
                users_by_date[date_str] = 0
            users_by_date[date_str] += 1
    
    # Sort dates
    sorted_dates = sorted(users_by_date.keys(), reverse=True)
    
    # Build message
    message = f"""📊 **USER STATISTICS**

👥 **Total Users:** {total_users}

**📅 New Users Breakdown:**"""
    
    for date in sorted_dates:
        count = users_by_date[date]
        if date == "unknown":
            message += f"\n❓ Unknown date: {count} user(s)"
        else:
            message += f"\n📌 {date}: {count} user(s)"
    
    # Add some more stats
    total_downloads = sum(u.get("daily_count", 0) for u in actual_users.values() if isinstance(u, dict))
    total_bans = len(banned_users)
    
    message += f"\n\n**📈 Additional Stats:**"
    message += f"\n⬇️ Total Downloads Tracked: {total_downloads}"
    message += f"\n🚫 Banned Users: {total_bans}"
    
    await update.message.reply_text(message, parse_mode="Markdown")


async def off_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Turn off/stop the bot (admin only)."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    try:
        await update.message.reply_text("🛑 Bot is shutting down...")
        logger.info("🛑 Bot shutdown command executed by admin")
        await context.application.stop()
    except Exception as e:
        logger.error(f"Error shutting down bot: {e}")
        await update.message.reply_text(f"❌ Error: {e}")


async def on_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Check if bot is online/running (admin only)."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    try:
        users_count = len([k for k in load_db().keys() if not k.startswith("_")])
        queue_count = len(user_queues)
        cache_count = len(os.listdir(CACHE_DIR)) if os.path.exists(CACHE_DIR) else 0
        
        status_msg = f"""🟢 **BOT IS ONLINE**

📊 **Status:**
✅ Bot Running
👥 Active Users: {users_count}
⏳ Queue Count: {queue_count}
📦 Cache Files: {cache_count}
🚫 Banned Users: {len(banned_users)}
♾️ Unlimited Users: {len(unlimited_users)}

Commands available - Use /help for more info"""
        
        await update.message.reply_text(status_msg, parse_mode="Markdown")
        logger.info(f"Bot status checked by admin")
        
    except Exception as e:
        await update.message.reply_text(f"❌ Error checking status: {e}")


async def eval_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Execute Python code in bot (admin only, password protected)."""
    admin_id = update.effective_user.id
    if admin_id != ADMIN_ID:
        await update.message.reply_text("❌ You don't have permission to use this command.")
        return
    
    # Check if password and code are provided
    if not context.args:
        await update.message.reply_text("❌ Usage: /eval <password> <code>\n\nExample: /eval 8920 print('hello')")
        return
    
    if len(context.args) < 2:
        await update.message.reply_text("❌ Password required. Usage: /eval <password> <code>")
        return
    
    password = context.args[0]
    code = " ".join(context.args[1:])
    
    # Check password
    if password != "8920":
        await update.message.reply_text("❌ Wrong password!")
        logger.warning(f"Failed eval attempt with wrong password from user {admin_id}")
        return
    
    try:
        # Create a safe execution environment
        safe_dict = {
            "db": load_db(),
            "user_queues": user_queues,
            "banned_users": banned_users,
            "unlimited_users": unlimited_users,
            "CACHE_DIR": CACHE_DIR,
            "ADMIN_ID": ADMIN_ID,
            "save_db": save_db,
            "load_db": load_db,
            "__builtins__": {"print": print, "len": len, "str": str, "int": int, "dict": dict, "list": list}
        }
        
        # Execute code
        exec(code, safe_dict)
        output = safe_dict.get("__output__", "✅ Code executed successfully")
        
        await update.message.reply_text(f"✅ Code executed:\n\n{output}")
        logger.info(f"Code executed by admin: {code[:50]}...")
        
    except Exception as e:
        error_msg = f"❌ Error executing code:\n\n{type(e).__name__}: {str(e)}"
        await update.message.reply_text(error_msg)
        logger.error(f"Error in eval_cmd: {e}")


# ---------------- Main & entry ----------------

def main():
    # Initialize cache directory and database
    init_cache_dir()
    load_db()  # Initialize DB
    load_banned_users()  # Load banned users from database
    load_unlimited_users()  # Load unlimited users from database
    load_restricted_keywords()  # Load restricted keywords from database
    
    app = Application.builder().token(BOT_TOKEN).concurrent_updates(True).build()

    # Commands
    app.add_handler(CommandHandler("start", start_cmd))
    app.add_handler(CommandHandler("help", help_cmd))
    app.add_handler(CommandHandler("video", video_cmd))
    app.add_handler(CommandHandler("audio", audio_cmd))
    app.add_handler(CommandHandler("shorts", shorts_cmd))
    app.add_handler(CommandHandler("status", status_cmd))
    app.add_handler(CommandHandler("stats", stats_cmd))
    app.add_handler(CommandHandler("history", history_cmd))
    app.add_handler(CommandHandler("youtube", youtube_cmd))
    app.add_handler(CommandHandler("ban", ban_user_cmd))
    app.add_handler(CommandHandler("unban", unban_user_cmd))
    app.add_handler(CommandHandler("setunlimited", set_unlimited_cmd))
    app.add_handler(CommandHandler("removeunlimited", remove_unlimited_cmd))
    app.add_handler(CommandHandler("TU", total_users_cmd))
    app.add_handler(CommandHandler("cancelall", cancel_all_cmd))
    app.add_handler(CommandHandler("broadcast", broadcast_cmd))
    app.add_handler(CommandHandler("addkey", addkey_cmd))
    app.add_handler(CommandHandler("delkey", delkey_cmd))
    app.add_handler(CommandHandler("cleanup", cleanup_cmd))
    app.add_handler(CommandHandler("cache", cache_cmd))
    app.add_handler(CommandHandler("logs", logs_cmd))
    app.add_handler(CommandHandler("off", off_cmd))
    app.add_handler(CommandHandler("on", on_cmd))
    app.add_handler(CommandHandler("eval", eval_cmd))

    # Messages
    app.add_handler(MessageHandler(filters.TEXT & (~filters.COMMAND), text_message_handler))
    app.add_handler(CallbackQueryHandler(callback_selection_handler))
    
    # Add error handler for timeout and other exceptions
    app.add_error_handler(error_handler)

    logger.info("=" * 50)
    logger.info("🎬 VIDEO DOWNLOADER BOT STARTING...")
    logger.info("=" * 50)
    logger.info("Commands available:")
    logger.info("  /video   - Download video (MP4/WebM)")
    logger.info("  /audio   - Download audio only")
    logger.info("  /shorts  - Download short videos (≤720p)")
    logger.info("  /stats   - View your download statistics")
    logger.info("  /status  - Check queue status")
    logger.info("=" * 50)
    app.run_polling()


async def error_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Handle errors with timeout recovery."""
    logger.error(f"Update {update} caused error: {context.error}")
    
    # Handle timeout errors gracefully
    if "TimedOut" in str(type(context.error).__name__) or "ConnectTimeout" in str(type(context.error).__name__):
        try:
            if update and update.effective_chat:
                await update.effective_chat.send_message("⚠️ Network timeout. Please try again in a moment.")
        except Exception:
            pass


if __name__ == "__main__":
    main() 