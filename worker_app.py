"""
Trackly Render Headless Browser Worker — Warm-Browser Edition (512MB RAM Tuned).
- Keeps a warm persistent Chromium browser process alive across requests and opens lightweight incognito contexts per request.
- Strict Semaphore(1) lock prevents OOM crashes on Render Free Tier (512MB RAM / 0.1 CPU).
- Auth via Bearer token (`RENDER_WORKER_API` env var).
- Expiry-aware Cookie Vault Injection (`cookie_objects` + `cookies` string, `.root_domain`, `secure=True`, X <-> Twitter mirror).
- Full-length webpage snapshot capture (dynamic auto-scroll until page height stabilizes, up to Chromium 32,000px bitmap ceiling).
- Explicit HF S3 upload diagnostics (`upload_status`, `upload_error`) so empty screenshot URLs never fail silently.
- Independent `/logs` dark live console, `/logs?format=json`, `/api/logs`, and `/logs.txt`.
"""
import asyncio
import base64
from collections import deque
import gc
import hashlib
import hmac
import random
import secrets
import threading
from contextlib import asynccontextmanager
import ipaddress
import logging
import math
import socket
import sys
import traceback
import os
import re
import time
from datetime import datetime, timedelta, timezone
from typing import Any, Dict, List, Optional, Tuple
from urllib.parse import urlparse, parse_qsl, urlencode, urlunparse

import httpx
from fastapi import FastAPI, Header, HTTPException, Request
from fastapi.responses import JSONResponse, HTMLResponse, PlainTextResponse
from fastapi.middleware.gzip import GZipMiddleware
from playwright.async_api import async_playwright


IST_OFFSET = timezone(timedelta(hours=5, minutes=30))

_LOG_RING = deque(maxlen=1500)
_LOG_SEQ = 0
DEFAULT_LOG_WEBHOOK_URL = ""
_DISCORD_MSG_ID_FILE = "/tmp/trackly_worker_discord_msg_id.json"

_LAST_DISCORD_SEQ = 0
_DISCORD_MSG_ID = ""
_DISCORD_WEBHOOK_URL = (
    os.getenv("DISCORD_LOGS_WEBHOOK_URL")
    or os.getenv("LOG_WEBHOOK_URL")
    or DEFAULT_LOG_WEBHOOK_URL
).strip()
_DISCORD_LOGS_ENABLED = bool(
    _DISCORD_WEBHOOK_URL
    and str(os.getenv("ENABLE_DISCORD_LOGS", "false")).strip().lower() in ("1", "true", "yes", "on")
    and str(os.getenv("DISCORD_LOGS_ENABLED", "0")).strip().lower() in ("1", "true", "yes", "on")
)
WORKER_LOGS_ENABLED = True  # Independent per-worker live logs (always ON)
_DISCORD_WEBHOOK_DEAD = False
_DISCORD_CONSECUTIVE_404 = 0
_DISCORD_SYNC_TASK = None
_DISCORD_WAKE_EVENT: Optional[asyncio.Event] = None
_DISCORD_PUSH_LOCK: Optional[asyncio.Lock] = None
_DISCORD_LAST_PUSH_AT = ""
_DISCORD_LAST_STATUS = "idle"
_DISCORD_LAST_ERROR = ""
_DISCORD_PUSH_COUNT = 0
WORKER_NAME = (os.getenv("WORKER_NAME") or os.getenv("RENDER_SERVICE_NAME") or "Render-Worker").strip()

def _pretty_worker_log_filename() -> str:
    m = re.search(r"(\d+)", WORKER_NAME)
    if m:
        return f"Render Worker {m.group(1)} logs.txt"
    clean = re.sub(r"[^A-Za-z0-9 _-]+", "", WORKER_NAME).strip() or "Render Worker"
    return f"{clean} logs.txt" 


def _get_container_ram_mb() -> float:
    """Reads live container RAM usage (MB) from cgroup v2/v1 or /proc/*/status (Python + Chromium)."""
    for cg_path in ("/sys/fs/cgroup/memory.current", "/sys/fs/cgroup/memory/memory.usage_in_bytes"):
        try:
            if os.path.exists(cg_path):
                with open(cg_path, "r") as f:
                    val = int(f.read().strip())
                if 0 < val < 64 * 1024 * 1024 * 1024:
                    return round(val / (1024 * 1024), 1)
        except Exception:
            pass
    # Fallback: sum VmRSS of all visible processes in /proc
    total_kb = 0
    try:
        for entry in os.listdir("/proc"):
            if entry.isdigit():
                try:
                    with open(f"/proc/{entry}/status", "r") as f:
                        for ln in f:
                            if ln.startswith("VmRSS:"):
                                total_kb += int(ln.split()[1])
                                break
                except Exception:
                    pass
    except Exception:
        pass
    return round(total_kb / 1024.0, 1)


def _mask_worker_secrets(text: str) -> str:
    """Variable-Form Secret Redaction: masks secrets as ${ENV_VAR_NAME} so zero secrets leak while keeping bug root-cause clear."""
    out = str(text or "")
    if "DEFAULT_LOG_WEBHOOK_URL" in globals() and DEFAULT_LOG_WEBHOOK_URL and DEFAULT_LOG_WEBHOOK_URL in out:
        out = out.replace(DEFAULT_LOG_WEBHOOK_URL, "${LOG_WEBHOOK_URL}")
    named_vars = (
        "HF_SECRET_KEY",
        "HF_KEY_ID",
        "MASTER_API_TOKEN",
        "WORKER_API_TOKEN",
        "RENDER_WORKER_API",
        "API_TOKEN",
        "LOG_WEBHOOK_URL",
        "DISCORD_LOGS_WEBHOOK_URL",
    )
    pairs = []
    seen = set()
    for k in named_vars:
        sv = (os.getenv(k) or "").strip()
        if sv and len(sv) > 5 and sv not in seen:
            seen.add(sv)
            pairs.append((sv, f"${{{k}}}"))
    pairs.sort(key=lambda x: len(x[0]), reverse=True)
    for sv, ph in pairs:
        if sv in out:
            out = out.replace(sv, ph)
    def _bearer_sub(m):
        s = m.group(0)
        return s if "${" in s else "Bearer ${BEARER_TOKEN}"
    out = re.sub(r"Bearer\s+[A-Za-z0-9_\-.:]{10,}", _bearer_sub, out, flags=re.I)
    out = re.sub(r"(token|secret|password|api_key)=([^&\s\"']+)", lambda m: m.group(0) if "${" in m.group(0) else f"{m.group(1)}=${{{m.group(1).upper()}_VALUE}}", out, flags=re.I)
    return out


def _emit_render_log(level: str, msg: str) -> str:
    """Writes immediately to unbuffered stdout, local /logs ring buffer, AND Trackly unified /logs queue."""
    now_dt = datetime.now(IST_OFFSET)
    ts = now_dt.strftime("%Y-%m-%d %H:%M:%S")
    safe_msg = _mask_worker_secrets(msg)
    global _LOG_SEQ
    raw_lvl = str(level or "INFO").upper()
    norm_lvl = "WARNING" if raw_lvl == "WARN" else raw_lvl
    line = f"[{ts}] [{norm_lvl}] [{WORKER_NAME}] {safe_msg}"
    # Keep routine [HEALTH] OK on stdout only so buffers stay reserved for captures & bugs
    if not (norm_lvl == "INFO" and safe_msg.startswith("[HEALTH] OK")):
        _LOG_SEQ += 1
        _LOG_RING.append((_LOG_SEQ, norm_lvl, line))
        # Also feed local /api/logs ring buffer AND Trackly unified /api/internal/worker-logs forwarder queue!
        try:
            ring = globals().get("_WORKER_LOGS_RING")
            if ring is not None and globals().get("WORKER_LOGS_ENABLED", True):
                globals()["_WORKER_LOG_SEQ"] = int(globals().get("_WORKER_LOG_SEQ", 0)) + 1
                redacted = re.sub(r"(cookie|password|secret|api_key|token)\s*[:=]\s*[^\s;,&\"']+", r"\1=[REDACTED]", safe_msg[:2000], flags=re.I)
                ring.append({
                    "id": globals()["_WORKER_LOG_SEQ"],
                    "timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                    "ts_epoch": round(time.time(), 3),
                    "source": WORKER_NAME,
                    "level": norm_lvl,
                    "logger": "worker_app",
                    "message": redacted,
                })
            q = globals().get("_WORKER_LOG_QUEUE")
            if q is not None and globals().get("WORKER_LOGS_ENABLED", True):
                q.append({
                    "timestamp": ts,
                    "ts_epoch": round(time.time(), 3),
                    "level": norm_lvl,
                    "source": WORKER_NAME,
                    "logger": "worker_app",
                    "message": safe_msg[:3000],
                })
        except Exception:
            pass
    try:
        sys.stdout.write(line + "\n")
        sys.stdout.flush()
    except Exception:
        print(line, flush=True)
    return line

class _RenderLoggerProxy:
    def info(self, msg, *args):
        text = (msg % args) if args else str(msg)
        _emit_render_log("INFO", text)
    def warning(self, msg, *args):
        text = (msg % args) if args else str(msg)
        _emit_render_log("WARN", text)
    def error(self, msg, *args):
        text = (msg % args) if args else str(msg)
        _emit_render_log("ERROR", text)

logger = _RenderLoggerProxy()

_SESSION_TX_BYTES = 0
# Independent per-worker live logs: always ON (no Trackly enable/disable needed)
WORKER_LOGS_ENABLED = True
app = FastAPI(title="Trackly Render Browser Worker", docs_url=None, redoc_url=None, openapi_url=None)
app.add_middleware(GZipMiddleware, minimum_size=1024)


ALLOWED_TRACKLY_ORIGINS = {
    u.strip().rstrip("/").lower()
    for u in (os.getenv("TRACKLY_URL") or "").split(",")
    if u.strip()
}

RENDER_WORKER_API = (
    os.getenv("WORKER_API_TOKEN")
    or os.getenv("RENDER_WORKER_API")
    or os.getenv("API_TOKEN")
    or ""
).strip()
HF_REGION = "us-east-1"
HF_SERVICE = "s3"
HF_MAX_FILE_BYTES = 52_428_800          # 50 MiB hard cap
HF_PRESIGN_MAX_SECONDS = 7 * 86400      # 604,800s (7 days max presigned URL)

HF_ENDPOINT = (os.getenv("HF_ENDPOINT") or "").strip().rstrip("/")
HF_KEY_ID = (os.getenv("HF_KEY_ID") or "").strip()
HF_SECRET_KEY = (os.getenv("HF_SECRET_KEY") or "").strip()
HF_BUCKET = (os.getenv("HF_BUCKET") or "trackly").strip().strip("/") or "trackly"

def _get_active_worker_token() -> str:
    return (
        os.getenv("WORKER_API_TOKEN")
        or os.getenv("RENDER_WORKER_API")
        or os.getenv("API_TOKEN")
        or RENDER_WORKER_API
        or ""
    ).strip()

def _get_allowed_origins() -> set:
    env_val = (os.getenv("TRACKLY_URL") or "").strip()
    if env_val:
        return {u.strip().rstrip("/").lower() for u in env_val.split(",") if u.strip()}
    return ALLOWED_TRACKLY_ORIGINS

def _extract_host_only(val: str) -> str:
    raw = str(val or "").strip().rstrip("/").lower()
    if not raw:
        return ""
    parsed = urlparse(raw if "://" in raw else f"https://{raw}")
    return (parsed.hostname or "").strip().lower()


def _get_allowed_trackly_hosts() -> set:
    return {_extract_host_only(u) for u in _get_allowed_origins() if _extract_host_only(u)}

def _verify_trackly_caller(request: Request):
    """Domain-only TRACKLY_URL verification — no API token required.
    Accepts requests only when X-Trackly-Origin / Origin / Referer matches
    a domain configured in TRACKLY_URL (comma-separated URLs or bare hostnames)."""
    allowed_raw = _get_allowed_origins()
    if not allowed_raw:
        logger.error("[AUTH-FAIL] TRACKLY_URL allowlist not configured; rejecting (fail-closed)")
        raise HTTPException(status_code=503, detail="TRACKLY_URL not configured on worker")
    allowed_hosts = {_extract_host_only(u) for u in allowed_raw if _extract_host_only(u)}
    _raw_co = (
        request.headers.get("x-trackly-origin")
        or request.headers.get("origin")
        or request.headers.get("referer")
        or ""
    ).strip()
    caller_host = _extract_host_only(_raw_co)
    if not caller_host or caller_host not in allowed_hosts:
        logger.warning("[AUTH-FAIL] Rejected caller host=%r not in TRACKLY_URL=%s", caller_host, sorted(allowed_hosts))
        raise HTTPException(status_code=403, detail="Origin domain not in TRACKLY_URL allowlist")

_BROWSER_LOCK = asyncio.Semaphore(1)
_PENDING_QUEUE = 0
_MAX_PENDING_QUEUE = max(1, min(16, int(os.getenv("MAX_PENDING_QUEUE") or "4")))
_CAPTURE_WATCHDOG_SEC = max(20.0, min(90.0, float(os.getenv("CAPTURE_WATCHDOG_SEC") or "55")))
_DNS_SAFE_CACHE: Dict[str, Tuple[float, bool]] = {}
_BG_TASKS: List[asyncio.Task] = []
_START_MONO = time.time()
_STATS: Dict[str, Any] = {
    "captures_ok": 0,
    "captures_err": 0,
    "total_active_ms": 0,
    "started_at": datetime.now(timezone.utc).isoformat(),
}

# Warm persistent Playwright/Browser handle (recycled every 25 captures to keep RAM < 280MB)
_PW_STATE: Dict[str, Any] = {"pw": None, "browser": None, "uses": 0, "last_used_ts": 0.0}
_HTTP_CLIENT: Optional[httpx.AsyncClient] = None

def _get_http_client() -> httpx.AsyncClient:
    global _HTTP_CLIENT
    if _HTTP_CLIENT is None or _HTTP_CLIENT.is_closed:
        _HTTP_CLIENT = httpx.AsyncClient(timeout=httpx.Timeout(18.0, connect=6.0), limits=httpx.Limits(max_connections=10, max_keepalive_connections=5))
    return _HTTP_CLIENT

_MAX_USES_PER_BROWSER = int(os.getenv("MAX_USES_PER_BROWSER") or "2")
_RAM_RECYCLE_MB = float(os.getenv("RAM_RECYCLE_MB") or "220")
_IDLE_CLOSE_SECONDS = float(os.getenv("BROWSER_IDLE_CLOSE_SECONDS") or "35")


def _get_total_tree_rss_mb() -> float:
    """Sums RSS memory (MB) across Python + Playwright Node + all Chromium child processes on Linux (Render 512MB Guard)."""
    total_kb = 0
    try:
        for entry in os.listdir("/proc"):
            if not entry.isdigit():
                continue
            try:
                with open(f"/proc/{entry}/status", "r", encoding="utf-8", errors="ignore") as f:
                    for line in f:
                        if line.startswith("VmRSS:"):
                            parts = line.split()
                            if len(parts) >= 2 and parts[1].isdigit():
                                total_kb += int(parts[1])
                            break
            except Exception:
                continue
    except Exception:
        pass
    return round(total_kb / 1024.0, 1)

LOW_MEM_CHROMIUM_ARGS = [
    "--no-sandbox",
    "--disable-setuid-sandbox",
    "--disable-dev-shm-usage",
    "--disable-gpu",
    "--disable-software-rasterizer",
    "--disable-extensions",
    "--disable-background-networking",
    "--disable-default-apps",
    "--disable-sync",
    "--disable-translate",
    "--disable-blink-features=AutomationControlled",
    "--metrics-recording-only",
    "--mute-audio",
    "--no-first-run",
    "--renderer-process-limit=1",
    "--js-flags=--max-old-space-size=96",
    "--disable-gpu-shader-disk-cache",
    "--disable-site-isolation-trials",
    "--disable-features=IsolateOrigins,site-per-process,Translate,BackForwardCache,MediaRouter",
    "--disk-cache-size=1",
    "--media-cache-size=1",
    "--aggressive-cache-discard",
    "--disable-accelerated-2d-canvas",
    "--disable-canvas-aa",
    "--font-render-hinting=none",
]

FAST_SCREENSHOT_CSS = """
*, *::before, *::after {
  animation-duration: 0s !important;
  animation-delay: 0s !important;
  transition-duration: 0s !important;
  transition-delay: 0s !important;
  scroll-behavior: auto !important;
  backdrop-filter: none !important;
  -webkit-backdrop-filter: none !important;
}
"""

_LOCATION_PROFILES = {
    "india": ("en-IN", "Asia/Kolkata"),
    "mumbai": ("en-IN", "Asia/Kolkata"),
    "bangalore": ("en-IN", "Asia/Kolkata"),
    "delhi": ("en-IN", "Asia/Kolkata"),
    "us": ("en-US", "America/New_York"),
    "usa": ("en-US", "America/New_York"),
    "united states": ("en-US", "America/New_York"),
    "virginia": ("en-US", "America/New_York"),
    "oregon": ("en-US", "America/Los_Angeles"),
    "california": ("en-US", "America/Los_Angeles"),
    "uk": ("en-GB", "Europe/London"),
    "london": ("en-GB", "Europe/London"),
    "united kingdom": ("en-GB", "Europe/London"),
    "europe": ("en-GB", "Europe/Berlin"),
    "germany": ("de-DE", "Europe/Berlin"),
    "frankfurt": ("de-DE", "Europe/Berlin"),
    "singapore": ("en-SG", "Asia/Singapore"),
    "japan": ("ja-JP", "Asia/Tokyo"),
    "tokyo": ("ja-JP", "Asia/Tokyo"),
    "australia": ("en-AU", "Australia/Sydney"),
    "sydney": ("en-AU", "Australia/Sydney"),
    "canada": ("en-CA", "America/Toronto"),
}

def _resolve_location_profile(loc_raw: str) -> Tuple[str, str]:
    s = (loc_raw or "").strip().lower()
    if not s or s == "auto":
        return ("en-US", "Asia/Kolkata")
    for k, prof in _LOCATION_PROFILES.items():
        if k in s:
            return prof
    return ("en-US", "Asia/Kolkata")


STEALTH_INIT_JS = r"""
(() => {
  try {
    Object.defineProperty(navigator, 'webdriver', { get: () => undefined });
    Object.defineProperty(navigator, 'languages', { get: () => ['en-US', 'en'] });
    Object.defineProperty(navigator, 'hardwareConcurrency', { get: () => 8 });
    Object.defineProperty(navigator, 'deviceMemory', { get: () => 8 });
    if (!window.chrome) window.chrome = { runtime: {}, loadTimes: () => ({}), csi: () => ({}) };
    if (window.navigator && window.navigator.permissions && window.navigator.permissions.query) {
      const origQuery = window.navigator.permissions.query.bind(window.navigator.permissions);
      window.navigator.permissions.query = (p) => (
        p && p.name === 'notifications'
          ? Promise.resolve({ state: Notification.permission })
          : origQuery(p)
      );
    }
    try {
      const getParam = WebGLRenderingContext.prototype.getParameter;
      WebGLRenderingContext.prototype.getParameter = function(param) {
        if (param === 37445) return 'Google Inc. (Qualcomm)';
        if (param === 37446) return 'ANGLE (Qualcomm, Adreno (TM) 740, OpenGL ES 3.2)';
        return getParam.apply(this, arguments);
      };
    } catch (e) {}
  } catch (e) {}
})();
"""

CLEAN_OVERLAYS_AND_QR_JS = r"""
() => {
  const report = { clicked: [], hidden: 0, onetap: false };
  try {
    // 1. Click dismiss / "Not now" / "Continue in browser" / "No thanks" buttons on IG, FB, X, Reddit, YouTube, Dailymotion, TikTok, etc.
    const dismissTexts = new Set([
      'not now', 'maybe later', 'no thanks', 'skip', 'dismiss', 'close', 'cancel',
      'continue in browser', 'continue on web', 'stay on web', 'use web', 'continue',
      'reject all', 'accept all', 'allow all cookies', 'accept cookies', 'decline optional cookies',
      'only allow essential cookies', 'essential cookies only', 'i agree', 'got it',
      'block', 'deny', 'never', "don't allow", 'do not allow', 'no, thanks',
      "yes, i'm over 18", 'yes, i am over 18', 'continue to site', 'remind me later'
    ]);
    document.querySelectorAll('button, [role="button"], a').forEach(el => {
      try {
        const txt = (el.innerText || el.textContent || '').trim().toLowerCase().replace(/\s+/g, ' ');
        if (!txt || txt.length > 36) return;
        const inDialog = !!el.closest('[role="dialog"], [aria-modal="true"], [class*="modal" i], [class*="popup" i], [class*="overlay" i], [class*="sheet" i], [class*="banner" i], [class*="consent" i], [class*="prompt" i], [class*="interstitial" i]');
        const isNotNow = (txt === 'not now' || txt === 'maybe later' || txt === 'no thanks' || txt === 'continue in browser' || txt === 'reject all' || txt === 'allow all cookies');
        if (dismissTexts.has(txt) && (inDialog || isNotNow)) {
          const st = window.getComputedStyle(el);
          if (st.display !== 'none' && st.visibility !== 'hidden') { el.click(); report.clicked.push((el.innerText || el.getAttribute('aria-label') || 'btn').trim().slice(0, 32)); }
        }
      } catch (e) {}
    });

    const closeSelectors = [
      'button[aria-label*="close" i]', 'button[aria-label*="dismiss" i]',
      '[role="dialog"] button[aria-label*="close" i]',
      '.modal-close', '.popup-close', '.close-popup', '.close-modal',
      '[class*="close-btn" i]', '[id*="close-popup" i]', '[id*="close-modal" i]'
    ];
    closeSelectors.forEach(sel => {
      document.querySelectorAll(sel).forEach(el => {
        try {
          const st = window.getComputedStyle(el);
          if (st.display !== 'none' && st.visibility !== 'hidden') { el.click(); report.clicked.push((el.innerText || el.getAttribute('aria-label') || 'btn').trim().slice(0, 32)); }
        } catch (e) {}
      });
    });

    // 2. Remove QR code images/canvases/widgets & Telegram/App promo popups (HDHub4u & general)
    const qrRe = /(qrcode|qr[-_]?code|chart\.googleapis\.com\/chart\?.*cht=qr|api\.qrserver\.com|quickchart\.io\/qr|goqr\.me|scan\s*qr|scan\s*to\s*join|join\s*(our\s*)?telegram|t\.me\/|download\s*app\s*qr)/i;
    document.querySelectorAll('img, svg, canvas, iframe').forEach(el => {
      const attrs = [
        el.getAttribute('src') || '',
        el.getAttribute('data-src') || '',
        el.getAttribute('alt') || '',
        el.getAttribute('title') || '',
        el.id || '',
        typeof el.className === 'string' ? el.className : ''
      ].join(' ');
      if (qrRe.test(attrs)) {
        const box = el.closest('[class*="modal" i],[class*="popup" i],[class*="overlay" i],[class*="qr" i],[id*="qr" i],[class*="telegram" i],[class*="banner" i]') || el;
        box.style.setProperty('display', 'none', 'important'); report.hidden++;
        box.style.setProperty('visibility', 'hidden', 'important');
        box.style.setProperty('opacity', '0', 'important');
      }
    });

    // 3. Hide leftover Social App-Nag, Save-Login-Info, Notifications, Cookie, QR & Adblock modals/overlays
    const overlayRe = /(save\s*your\s*login\s*info|turn\s*on\s*notifications|allow\s*location|save\s*location|know\s*your\s*location|use\s*your\s*location|share\s*your\s*location|location\s*permission|open\s*(in\s*)?(the\s*)?(instagram|facebook|reddit|youtube|tiktok|x|twitter)?\s*app|get\s*the\s*app|use\s*the\s*app|see\s*reddit\s*in|qr[-_ ]?code|scan\s*qr|join\s*telegram|t\.me\/|cookie[-_ ]?(banner|consent|notice)|onetrust|fc-consent|adblock|disable\s*adblock|popup[-_ ]?overlay|modal[-_ ]?backdrop)/i;
    const vw = window.innerWidth || 390;
    const vh = window.innerHeight || 844;
    document.querySelectorAll('div, section, aside, dialog, [role="dialog"], [aria-modal="true"]').forEach(el => {
      if (el.tagName === 'HEADER' || el.tagName === 'NAV' || el.closest('header, nav')) return;
      const st = window.getComputedStyle(el);
      const pos = st.position;
      const z = parseInt(st.zIndex || '0', 10) || 0;
      const idCls = (el.id || '') + ' ' + (typeof el.className === 'string' ? el.className : '');
      const txt = (el.innerText || '').slice(0, 320);
      const isModalRole = el.getAttribute('role') === 'dialog' || el.getAttribute('aria-modal') === 'true';

      if (isModalRole && overlayRe.test(txt)) {
        el.style.setProperty('display', 'none', 'important'); report.hidden++;
        el.style.setProperty('pointer-events', 'none', 'important');
        return;
      }
      if ((pos === 'fixed' || pos === 'sticky' || pos === 'absolute') && (z >= 40 || isModalRole)) {
        if (overlayRe.test(idCls) || overlayRe.test(txt)) {
          el.style.setProperty('display', 'none', 'important'); report.hidden++;
          el.style.setProperty('pointer-events', 'none', 'important');
          return;
        }
        const rect = el.getBoundingClientRect();
        if (pos === 'fixed' && z >= 999 && rect.width >= vw * 0.85 && rect.height >= vh * 0.65) {
          if (el.querySelector('img[src*="qr" i], canvas, a[href*="t.me"], [class*="qr" i], [class*="popup" i], [class*="modal" i]') || overlayRe.test(txt)) {
            el.style.setProperty('display', 'none', 'important'); report.hidden++;
          }
        }
      }
    });

    // 4. Unlock body & html scrolling so full-page start-to-end capture works on all sites
    document.documentElement.style.setProperty('overflow', 'auto', 'important');
    document.documentElement.style.setProperty('height', 'auto', 'important');
    if (document.body) {
      document.body.style.setProperty('overflow', 'auto', 'important');
      document.body.style.setProperty('height', 'auto', 'important');
      document.body.classList.remove('modal-open', 'no-scroll', 'overflow-hidden');
    }
    const btxt = ((document.body && document.body.innerText) || '').toLowerCase();
    if (btxt.includes('save your login info') || location.pathname.includes('/accounts/onetap')) report.onetap = true;
  } catch (e) {}
  return report;
}
"""

EAGER_IMG_JS = r"""
async (maxScroll) => {
  try {
    const cap = Number(maxScroll) || 100000;
    const rootEl = document.getElementById('react-root');
    if (rootEl) {
      rootEl.style.setProperty('overflow', 'visible', 'important');
      rootEl.style.setProperty('height', 'auto', 'important');
    }
    document.querySelectorAll('img').forEach(img => {
      img.loading = 'eager';
      const ds = img.getAttribute('data-src') || img.getAttribute('data-lazy-src') || img.getAttribute('data-original');
      if (ds && (!img.src || img.src.startsWith('data:image') || img.src.includes('placeholder'))) {
        img.src = ds;
      }
    });
    const h = Math.min(Math.max(document.body.scrollHeight || 1600, document.documentElement.scrollHeight || 1600), cap);
    const step = h > 15000 ? 2800 : 1600;
    for (let y = 0; y <= h; y += step) {
      window.scrollTo(0, y);
      await new Promise(r => setTimeout(r, 25));
    }
    window.scrollTo(0, 0);
    await new Promise(r => setTimeout(r, 100));
  } catch (e) {}
}
"""


def _strip_download_params(url: str) -> str:
    """Ensures unsigned legacy workers.dev URLs open as inline previews; NEVER tampers with v7 signed URLs."""
    u = (url or "").strip()
    if not u or "workers.dev" not in u.lower():
        return u
    low = u.lower()
    if "signature=" in low or "&sig=" in low or "?sig=" in low or "ed25519_sig=" in low:
        return u
    try:
        p = urlparse(u)
        qs = [(k, v) for k, v in parse_qsl(p.query, keep_blank_values=True) if k.lower() not in ("dl", "download", "attachment", "force_download")]
        return urlunparse((p.scheme, p.netloc, p.path, p.params, urlencode(qs), p.fragment))
    except Exception:
        return re.sub(r"([?&])(dl|download)=[^&]*(&|$)", lambda m: m.group(1) if m.group(3) else "", u).rstrip("?&")


def _check_auth(auth_header: Optional[str]):
    if not RENDER_WORKER_API:
        logger.error("[AUTH-FAIL] RENDER_WORKER_API env var not configured; rejecting request (fail-closed)")
        raise HTTPException(status_code=503, detail="Worker RENDER_WORKER_API not configured")
    raw = (auth_header or "").strip()
    token = raw[7:].strip() if raw.lower().startswith("bearer ") else raw
    if not token or not hmac.compare_digest(token, RENDER_WORKER_API):
        logger.warning("[AUTH-FAIL] Rejected unauthorized request (bad RENDER_WORKER_API token)")
        raise HTTPException(status_code=401, detail="Invalid RENDER_WORKER_API token")


def _is_private_ip(ip_str: str) -> bool:
    try:
        ip = ipaddress.ip_address(ip_str.strip())
        if isinstance(ip, ipaddress.IPv6Address):
            if ip.ipv4_mapped is not None:
                ip = ip.ipv4_mapped
            elif ip.sixtofour is not None and _is_private_ip(str(ip.sixtofour)):
                return True
            elif ip.teredo is not None:
                if _is_private_ip(str(ip.teredo[0])) or _is_private_ip(str(ip.teredo[1])):
                    return True
        if ip.version == 4 and ip in ipaddress.ip_network("100.64.0.0/10"):
            return True
        return (
            not ip.is_global
            or ip.is_private
            or ip.is_loopback
            or ip.is_link_local
            or ip.is_multicast
            or ip.is_reserved
            or ip.is_unspecified
        )
    except ValueError:
        return True


def _is_obfuscated_or_local_host(host: str) -> bool:
    h = (host or "").strip().lower().rstrip(".")
    if not h:
        return True
    if h in ("localhost", "localhost.localdomain", "metadata.google.internal", "metadata", "ip6-localhost", "ip6-loopback"):
        return True
    if h.endswith((".local", ".internal", ".localhost", ".home.arpa", ".localdomain")):
        return True
    if re.fullmatch(r"\d+", h) or re.fullmatch(r"0x[0-9a-f]+", h):
        return True
    parts = h.split(".")
    if len(parts) in (2, 3, 4) and all(re.fullmatch(r"(?:0x[0-9a-f]+|0[0-7]+|\d+)", p) for p in parts):
        if any((p.startswith("0x") or (len(p) > 1 and p.startswith("0"))) for p in parts) or len(parts) < 4:
            return True
    return False


async def _validate_url(url: str) -> str:
    u = (url or "").strip()
    if not u.startswith(("http://", "https://")) or len(u) > 2048:
        raise HTTPException(status_code=400, detail="Only valid http/https URLs allowed")
    p = urlparse(u)
    host = (p.hostname or "").strip().lower()
    if _is_obfuscated_or_local_host(host):
        raise HTTPException(status_code=400, detail="Private/local/obfuscated URLs blocked")
    try:
        ipaddress.ip_address(host)
        if _is_private_ip(host):
            raise HTTPException(status_code=400, detail="Private/reserved IP blocked")
    except ValueError:
        try:
            loop = asyncio.get_running_loop()
            infos = await asyncio.wait_for(loop.getaddrinfo(host, None), timeout=4.0)
        except Exception:
            raise HTTPException(status_code=400, detail="Hostname could not be resolved (SSRF fail-closed)")
        if not infos:
            raise HTTPException(status_code=400, detail="Hostname returned no DNS records")
        for info in infos:
            if _is_private_ip(info[4][0]):
                raise HTTPException(status_code=400, detail="Hostname resolves to private IP")
    return u


def _root_cookie_domain(host: str) -> str:
    h = (host or "").strip().lower().lstrip(".")
    parts = [p for p in h.split(".") if p]
    if len(parts) <= 2:
        return f".{h}" if h else ""
    if len(parts) >= 3 and parts[-2] in ("co", "com", "org", "net", "gov", "ac") and len(parts[-1]) == 2:
        return "." + ".".join(parts[-3:])
    return "." + ".".join(parts[-2:])


def _normalize_same_site(val: Any) -> str:
    s = str(val or "").strip().lower()
    if s == "strict":
        return "Strict"
    if s in ("none", "no_restriction"):
        return "None"
    return "Lax"


def _build_playwright_cookies(url: str, cookie_objects: Any, cookie_str: str) -> Tuple[List[Dict[str, Any]], int]:
    parsed = urlparse(url)
    host = (parsed.hostname or "").lower()
    is_https = parsed.scheme == "https"
    root_dom = _root_cookie_domain(host) or host
    now_ts = time.time()
    out: List[Dict[str, Any]] = []
    seen = set()
    expired_skipped = 0

    def _add_one(name: str, value: str, domain: str = "", path: str = "/", secure: Optional[bool] = None, http_only: bool = False, same_site: str = "Lax", expires: Optional[float] = None):
        nonlocal expired_skipped
        n = (name or "").strip()
        v = str(value if value is not None else "").strip()
        if not n or any(ch in n for ch in (" ", "\t", "\r", "\n", ";", "=")):
            return
        if expires is not None and expires > 0:
            exp_sec = expires / 1000.0 if expires > 10_000_000_000 else expires
            if exp_sec <= now_ts:
                expired_skipped += 1
                return
        dom = (domain or "").strip().lower() or root_dom
        if not dom.startswith(".") and "." in dom and not n.startswith("__Host-"):
            dom = "." + dom
        if n.startswith("__Host-"):
            dom = host
            path = "/"
            secure = True
        sec = True if (secure is True or is_https or n.startswith("__Secure-")) else False
        ss = _normalize_same_site(same_site)
        if ss == "None":
            sec = True
        key = (n, dom, path)
        if key in seen:
            return
        seen.add(key)
        entry: Dict[str, Any] = {
            "name": n,
            "value": v,
            "domain": dom,
            "path": path or "/",
            "secure": sec,
            "httpOnly": bool(http_only),
            "sameSite": ss,
        }
        if expires is not None and expires > 0:
            entry["expires"] = expires / 1000.0 if expires > 10_000_000_000 else expires
        out.append(entry)

    def _cookie_matches_host(ck_dom: str, target_host: str) -> bool:
        c = (ck_dom or "").strip().lower().lstrip(".")
        t = (target_host or "").strip().lower().lstrip(".")
        if not c or not t:
            return True
        if t == c or t.endswith("." + c):
            return True
        # Explicit safe platform mirrors (same owner service)
        if (c.endswith("twitter.com") and (t == "x.com" or t.endswith(".x.com"))):
            return True
        if (c.endswith("x.com") and (t == "twitter.com" or t.endswith(".twitter.com"))):
            return True
        if (c.endswith("reddit.com") and t.endswith("reddit.com")):
            return True
        if (c.endswith("instagram.com") and t.endswith("instagram.com")):
            return True
        if ("google." in c and "google." in t):
            return True
        return False

    if isinstance(cookie_objects, list) and cookie_objects:
        for item in cookie_objects:
            if not isinstance(item, dict) or not item.get("name"):
                continue
            dom = str(item.get("domain") or "").strip()
            if dom and not _cookie_matches_host(dom, host):
                continue
            exp_raw = item.get("expirationDate", item.get("expires", item.get("expiry")))
            exp_val: Optional[float] = None
            try:
                if exp_raw not in (None, "", 0, -1):
                    exp_val = float(exp_raw)
            except Exception:
                exp_val = None
            _add_one(
                name=str(item.get("name") or ""),
                value=str(item.get("value") or ""),
                domain=dom,
                path=str(item.get("path") or "/"),
                secure=item.get("secure"),
                http_only=bool(item.get("httpOnly", False)),
                same_site=str(item.get("sameSite") or "Lax"),
                expires=exp_val,
            )
            if dom.lstrip(".").endswith("twitter.com") and host.endswith("x.com"):
                _add_one(str(item.get("name") or ""), str(item.get("value") or ""), ".x.com", str(item.get("path") or "/"), True, bool(item.get("httpOnly", False)), str(item.get("sameSite") or "Lax"), exp_val)
            elif dom.lstrip(".").endswith("x.com") and host.endswith("twitter.com"):
                _add_one(str(item.get("name") or ""), str(item.get("value") or ""), ".twitter.com", str(item.get("path") or "/"), True, bool(item.get("httpOnly", False)), str(item.get("sameSite") or "Lax"), exp_val)
            elif dom.lstrip(".").endswith("reddit.com") and host.endswith("reddit.com"):
                _add_one(str(item.get("name") or ""), str(item.get("value") or ""), ".reddit.com", str(item.get("path") or "/"), True, bool(item.get("httpOnly", False)), str(item.get("sameSite") or "Lax"), exp_val)
    elif cookie_str:
        clean_hdr = re.sub(r"^cookie:\s*", "", cookie_str.strip(), flags=re.I)
        for part in clean_hdr.split(";"):
            if "=" in part:
                k, v = part.split("=", 1)
                _add_one(k.strip(), v.strip(), root_dom, "/", is_https, False, "Lax")
                if host.endswith("x.com"):
                    _add_one(k.strip(), v.strip(), ".twitter.com", "/", True, False, "Lax")
                elif host.endswith("twitter.com"):
                    _add_one(k.strip(), v.strip(), ".x.com", "/", True, False, "Lax")

    if host.endswith("instagram.com"):
        _add_one("ig_nrcb", "1", ".instagram.com", "/", True, False, "Lax")
    elif host == "google.com" or host.endswith(".google.com") or host.endswith("youtube.com"):
        if not any(c["name"].upper() == "CONSENT" for c in out):
            _add_one("CONSENT", "YES+cb.20240101-01-p0.en+FX+000", root_dom, "/", True, False, "Lax")
    return out[:150], expired_skipped


async def _get_warm_browser():
    """Returns a low-RAM Chromium browser, recycling every 2 captures OR whenever container RSS >= 220MB to prevent Render 512MB OOM."""
    rss_mb = _get_total_tree_rss_mb()
    br = _PW_STATE.get("browser")
    if br is not None:
        if _PW_STATE.get("uses", 0) >= _MAX_USES_PER_BROWSER or rss_mb >= _RAM_RECYCLE_MB or not br.is_connected():
            logger.info("[BROWSER-OOM-GUARD] Recycling Chromium (uses=%s/%s rss=%.1fMB/%.0fMB connected=%s)", _PW_STATE.get("uses", 0), _MAX_USES_PER_BROWSER, rss_mb, _RAM_RECYCLE_MB, br.is_connected())
            await _close_warm_browser()
        else:
            _PW_STATE["uses"] = _PW_STATE.get("uses", 0) + 1
            _PW_STATE["last_used_ts"] = time.time()
            logger.info("[BROWSER] Reusing warm Chromium (use #%s/%s rss=%.1fMB)", _PW_STATE["uses"], _MAX_USES_PER_BROWSER, rss_mb)
            return br
    logger.info("[BROWSER] Launching fresh low-RAM Chromium (rss=%.1fMB)...", rss_mb)
    pw = await async_playwright().start()
    br = await pw.chromium.launch(headless=True, args=LOW_MEM_CHROMIUM_ARGS)
    _PW_STATE["pw"] = pw
    _PW_STATE["browser"] = br
    _PW_STATE["uses"] = 1
    _PW_STATE["last_used_ts"] = time.time()
    return br


async def _close_warm_browser():
    br = _PW_STATE.get("browser")
    pw = _PW_STATE.get("pw")
    _PW_STATE["browser"] = None
    _PW_STATE["pw"] = None
    _PW_STATE["uses"] = 0
    _PW_STATE["last_used_ts"] = 0.0
    try:
        if br is not None:
            await asyncio.wait_for(br.close(), timeout=4.0)
    except Exception:
        pass
    try:
        if pw is not None:
            await asyncio.wait_for(pw.stop(), timeout=4.0)
    except Exception:
        pass
    gc.collect()


async def _idle_browser_reaper_loop():
    """Closes idle Chromium after 35s of inactivity OR high RSS so Render 512MB Free Tier never OOMs."""
    while True:
        await asyncio.sleep(15.0)
        try:
            if _PW_STATE.get("browser") is None:
                continue
            if _BROWSER_LOCK.locked():
                continue
            idle_s = time.time() - float(_PW_STATE.get("last_used_ts") or 0.0)
            rss_mb = _get_total_tree_rss_mb()
            if idle_s >= _IDLE_CLOSE_SECONDS or rss_mb >= _RAM_RECYCLE_MB:
                async with _BROWSER_LOCK:
                    if _PW_STATE.get("browser") is not None:
                        logger.info("[BROWSER-REAPER] Auto-closing idle/heavy Chromium (idle=%.0fs rss=%.1fMB)", idle_s, rss_mb)
                        await _close_warm_browser()
        except Exception:
            pass


def _get_discord_wake_event() -> asyncio.Event:
    global _DISCORD_WAKE_EVENT
    if _DISCORD_WAKE_EVENT is None:
        _DISCORD_WAKE_EVENT = asyncio.Event()
    return _DISCORD_WAKE_EVENT


def _get_discord_push_lock() -> asyncio.Lock:
    global _DISCORD_PUSH_LOCK
    if _DISCORD_PUSH_LOCK is None:
        _DISCORD_PUSH_LOCK = asyncio.Lock()
    return _DISCORD_PUSH_LOCK


def _is_hooklistener_webhook(url: str) -> bool:
    u = (url or "").strip()
    if not u:
        return False
    try:
        p = urlparse(u)
        if p.scheme != "https":
            return False
        if (p.hostname or "").lower() not in ("app.hooklistener.com", "hooklistener.com"):
            return False
        parts = [seg for seg in p.path.split("/") if seg]
        return len(parts) >= 2 and parts[0] in ("w", "webhook", "webhooks")
    except Exception:
        return False


def _is_valid_discord_webhook(url: str) -> bool:
    u = (url or "").strip()
    if not u:
        return False
    if _is_hooklistener_webhook(u):
        return True
    try:
        p = urlparse(u)
        if p.scheme != "https":
            return False
        host = (p.hostname or "").lower()
        if host not in ("discord.com", "discordapp.com", "canary.discord.com", "ptb.discord.com"):
            return False
        return p.path.startswith("/api/webhooks/")
    except Exception:
        return False


def _apply_discord_webhook_config(webhook_url: str, enabled: bool, wake: bool = True):
    global _DISCORD_WEBHOOK_URL, _DISCORD_LOGS_ENABLED, _DISCORD_WEBHOOK_DEAD, _DISCORD_MSG_ID, _DISCORD_CONSECUTIVE_404, _DISCORD_LAST_ERROR
    new_u = str(webhook_url or "").strip()
    if new_u and not _is_valid_discord_webhook(new_u):
        logger.warning("[ADMIN-CMD] Rejected non-Discord webhook URL")
        new_u = ""
        enabled = False
    changed = (new_u != _DISCORD_WEBHOOK_URL) or (bool(enabled and new_u) != _DISCORD_LOGS_ENABLED)
    if new_u != _DISCORD_WEBHOOK_URL:
        _DISCORD_MSG_ID = ""
        _DISCORD_WEBHOOK_DEAD = False
        _DISCORD_CONSECUTIVE_404 = 0
        _DISCORD_LAST_ERROR = ""
    _DISCORD_WEBHOOK_URL = new_u
    _DISCORD_LOGS_ENABLED = bool(enabled and new_u)
    if _DISCORD_LOGS_ENABLED:
        _DISCORD_WEBHOOK_DEAD = False
        _DISCORD_CONSECUTIVE_404 = 0
    if wake and changed and _DISCORD_WAKE_EVENT is not None:
        try:
            _DISCORD_WAKE_EVENT.set()
        except Exception:
            pass
    return changed


def _get_discord_status_dict() -> Dict[str, Any]:
    return {
        "worker": WORKER_NAME,
        "enabled": bool(_DISCORD_LOGS_ENABLED and _DISCORD_WEBHOOK_URL),
        "configured": bool(_DISCORD_WEBHOOK_URL),
        "dead": bool(_DISCORD_WEBHOOK_DEAD),
        "message_id": _DISCORD_MSG_ID,
        "buffered_lines": len(_LOG_RING),
        "log_seq": _LOG_SEQ,
        "last_pushed_seq": _LAST_DISCORD_SEQ,
        "push_count": _DISCORD_PUSH_COUNT,
        "last_push_at": _DISCORD_LAST_PUSH_AT,
        "last_status": _DISCORD_LAST_STATUS,
        "last_error": _DISCORD_LAST_ERROR,
        "interval_seconds": 180,
        "ram_mb": _get_container_ram_mb(),
        "loop_running": bool(_DISCORD_SYNC_TASK is not None and not _DISCORD_SYNC_TASK.done()),
    }


_WORKER_SYNC_INTERVAL_SEC = max(60.0, min(900.0, float(os.getenv("LOG_WEBHOOK_INTERVAL_SEC") or "300")))


def _load_persisted_worker_msg_id(wh_url: str) -> str:
    try:
        if not os.path.exists(_DISCORD_MSG_ID_FILE):
            return ""
        import json as _json
        with open(_DISCORD_MSG_ID_FILE, "r", encoding="utf-8") as f:
            d = _json.load(f)
        wh_hash = hashlib.sha256(wh_url.encode("utf-8")).hexdigest()[:16]
        if isinstance(d, dict) and d.get("wh_hash") == wh_hash:
            return str(d.get("msg_id") or "").strip()
    except Exception:
        pass
    return ""


def _save_persisted_worker_msg_id(wh_url: str, msg_id: str) -> None:
    try:
        import json as _json
        wh_hash = hashlib.sha256(wh_url.encode("utf-8")).hexdigest()[:16]
        with open(_DISCORD_MSG_ID_FILE, "w", encoding="utf-8") as f:
            _json.dump({"wh_hash": wh_hash, "msg_id": str(msg_id or "").strip()}, f)
    except Exception:
        pass


def _parse_worker_discord_err_code(resp: httpx.Response) -> int:
    try:
        j = resp.json()
        if isinstance(j, dict):
            return int(j.get("code") or 0)
    except Exception:
        pass
    return 0
_WORKER_MIN_PUSH_GAP_SEC = 45.0
_WORKER_LAST_PUSH_MONO: float = 0.0
_WORKER_RATE_LIMIT_UNTIL: float = 0.0


def _parse_worker_discord_retry(resp: httpx.Response, default_sec: float = 60.0) -> float:
    raw = resp.headers.get("Retry-After") or resp.headers.get("X-RateLimit-Reset-After")
    if not raw:
        try:
            raw = (resp.json() or {}).get("retry_after")
        except Exception:
            raw = None
    try:
        val = float(raw) if raw is not None else default_sec
        if val > 3600.0:
            val = val / 1000.0
    except Exception:
        val = default_sec
    return max(30.0, min(600.0, val + random.uniform(4.0, 9.0)))


def _next_worker_delay_from_headers(resp: httpx.Response, base_sec: float) -> float:
    try:
        rem = resp.headers.get("X-RateLimit-Remaining")
        ra = resp.headers.get("X-RateLimit-Reset-After")
        if rem is not None and int(rem) <= 0 and ra:
            return max(base_sec, float(ra) + 4.0)
    except Exception:
        pass
    return base_sec


async def _push_worker_logs_once(cli: httpx.AsyncClient, force: bool = False) -> float:
    global _LAST_DISCORD_SEQ, _DISCORD_MSG_ID, _DISCORD_WEBHOOK_DEAD, _DISCORD_CONSECUTIVE_404
    global _DISCORD_LAST_PUSH_AT, _DISCORD_LAST_STATUS, _DISCORD_LAST_ERROR, _DISCORD_PUSH_COUNT
    global _WORKER_LAST_PUSH_MONO, _WORKER_RATE_LIMIT_UNTIL
    import json as _json

    async with _get_discord_push_lock():
        now_m = time.monotonic()
        if not force and _WORKER_RATE_LIMIT_UNTIL > now_m:
            return max(20.0, _WORKER_RATE_LIMIT_UNTIL - now_m)
        if not force and _WORKER_LAST_PUSH_MONO > 0 and (now_m - _WORKER_LAST_PUSH_MONO) < _WORKER_MIN_PUSH_GAP_SEC:
            return max(15.0, _WORKER_MIN_PUSH_GAP_SEC - (now_m - _WORKER_LAST_PUSH_MONO))

        wh = (_DISCORD_WEBHOOK_URL or DEFAULT_LOG_WEBHOOK_URL).strip()
        if not _DISCORD_LOGS_ENABLED or not wh or not _is_valid_discord_webhook(wh):
            _DISCORD_LAST_STATUS = "disabled"
            return _WORKER_SYNC_INTERVAL_SEC
        if _DISCORD_WEBHOOK_DEAD and not force:
            _DISCORD_LAST_STATUS = "webhook_404_paused"
            return 300.0

        if not _DISCORD_MSG_ID:
            _DISCORD_MSG_ID = _load_persisted_worker_msg_id(wh)

        cur_seq = _LOG_SEQ
        # Render Bandwidth Saver: skip re-uploading identical logs when nothing new occurred!
        if not force and _DISCORD_MSG_ID and cur_seq == _LAST_DISCORD_SEQ and _DISCORD_PUSH_COUNT > 0:
            _DISCORD_LAST_STATUS = "ok_idle_skipped"
            return _WORKER_SYNC_INTERVAL_SEC

        now_ist = datetime.now(IST_OFFSET).strftime("%d %b %Y, %I:%M:%S %p IST")
        fname = _pretty_worker_log_filename()
        lines = [e[2] if isinstance(e, tuple) else str(e) for e in _LOG_RING]
        txt = ("\n".join(lines) + "\n") if lines else f"[{now_ist}] [INFO] [{WORKER_NAME}] Worker online...\n"
        # Render Bandwidth Saver: cap attachment to latest 120KB (~1,200 lines) instead of 550KB
        raw = txt.encode("utf-8", errors="replace")[-120_000:]
        err_cnt = sum(1 for e in _LOG_RING if isinstance(e, tuple) and e[1] in ("ERROR", "CRITICAL"))
        cap = (
            f"🖥️ **{fname[:-9]} Live Logs** · Updated `{now_ist}` · RAM `{_get_container_ram_mb()}MB/512MB`"
            f" · `{len(lines)}` lines"
            + (f" · ⚠️ `{err_cnt}` errors" if err_cnt else "")
            + f" · Slot `+{int(_worker_stagger_offset_seconds())//60:02d}:{int(_worker_stagger_offset_seconds())%60:02d}s`"
        )
        files = {"files[0]": (fname, raw, "text/plain; charset=utf-8")}

        try:
            # 1. Single-file IN-PLACE PATCH (updates the exact same message & attachment)
            if _DISCORD_MSG_ID:
                _WORKER_LAST_PUSH_MONO = time.monotonic()
                r = await cli.patch(
                    f"{wh}/messages/{_DISCORD_MSG_ID}",
                    data={"payload_json": _json.dumps({"content": cap, "attachments": []})},
                    files=files,
                )
                if r.status_code in (200, 204):
                    _LAST_DISCORD_SEQ = cur_seq
                    _DISCORD_LAST_PUSH_AT = now_ist
                    _DISCORD_LAST_STATUS = "ok_patched"
                    _DISCORD_LAST_ERROR = ""
                    _DISCORD_PUSH_COUNT += 1
                    _DISCORD_CONSECUTIVE_404 = 0
                    _DISCORD_WEBHOOK_DEAD = False
                    return _next_worker_delay_from_headers(r, _WORKER_SYNC_INTERVAL_SEC)
                elif r.status_code == 429:
                    retry_s = _parse_worker_discord_retry(r, 60.0)
                    _WORKER_RATE_LIMIT_UNTIL = time.monotonic() + retry_s
                    _DISCORD_LAST_STATUS = "rate_limited"
                    _DISCORD_LAST_ERROR = f"HTTP 429 Retry-After={retry_s:.0f}s"
                    return retry_s
                elif r.status_code == 404:
                    # Distinguish deleted log message (code 10008) vs deleted webhook (code 10015)
                    err_code = _parse_worker_discord_err_code(r)
                    webhook_dead = (err_code == 10015)
                    if not webhook_dead and err_code != 10008:
                        probe = await cli.get(wh)
                        webhook_dead = (probe.status_code == 404)
                    if webhook_dead:
                        _DISCORD_CONSECUTIVE_404 += 1
                        _DISCORD_LAST_STATUS = "webhook_not_found"
                        _DISCORD_LAST_ERROR = "Discord webhook returned HTTP 404 (Unknown Webhook)"
                        if _DISCORD_CONSECUTIVE_404 >= 3:
                            _DISCORD_WEBHOOK_DEAD = True
                        return _WORKER_SYNC_INTERVAL_SEC
                    # Existing log message/file was deleted or missing -> clear stale ID & create new one!
                    _DISCORD_MSG_ID = ""
                    _save_persisted_worker_msg_id(wh, "")
                else:
                    # Non-404 error (5xx/400/403): NEVER clear _DISCORD_MSG_ID so we never create duplicates!
                    _DISCORD_LAST_STATUS = f"patch_http_{r.status_code}"
                    _DISCORD_LAST_ERROR = f"PATCH HTTP {r.status_code}: {(r.text or '')[:140]}"
                    try:
                        sys.stderr.write(f"[discord_worker_logs] {_DISCORD_LAST_ERROR}\n")
                    except Exception:
                        pass
                    return _WORKER_SYNC_INTERVAL_SEC

            # 2. Initial create (ONLY once per container boot, or when existing message was deleted/404)
            if not _DISCORD_MSG_ID:
                _WORKER_LAST_PUSH_MONO = time.monotonic()
                r = await cli.post(
                    f"{wh}?wait=true",
                    data={"payload_json": _json.dumps({"content": cap, "username": f"{fname[:-9]} Logs"})},
                    files=files,
                )
                if r.status_code == 404:
                    _DISCORD_CONSECUTIVE_404 += 1
                    _DISCORD_LAST_STATUS = "webhook_not_found"
                    _DISCORD_LAST_ERROR = "Discord webhook POST returned HTTP 404"
                    if _DISCORD_CONSECUTIVE_404 >= 3:
                        _DISCORD_WEBHOOK_DEAD = True
                    return _WORKER_SYNC_INTERVAL_SEC
                if r.status_code == 429:
                    retry_s = _parse_worker_discord_retry(r, 60.0)
                    _WORKER_RATE_LIMIT_UNTIL = time.monotonic() + retry_s
                    _DISCORD_LAST_STATUS = "rate_limited"
                    _DISCORD_LAST_ERROR = f"HTTP 429 Retry-After={retry_s:.0f}s"
                    return retry_s
                if r.status_code in (200, 201):
                    mid = str((r.json() or {}).get("id") or "").strip()
                    if mid:
                        _DISCORD_MSG_ID = mid
                        _save_persisted_worker_msg_id(wh, mid)
                    _LAST_DISCORD_SEQ = cur_seq
                    _DISCORD_LAST_PUSH_AT = now_ist
                    _DISCORD_LAST_STATUS = "ok_created"
                    _DISCORD_LAST_ERROR = ""
                    _DISCORD_PUSH_COUNT += 1
                    _DISCORD_CONSECUTIVE_404 = 0
                    _DISCORD_WEBHOOK_DEAD = False
                    return _next_worker_delay_from_headers(r, _WORKER_SYNC_INTERVAL_SEC)
                _DISCORD_LAST_STATUS = f"post_http_{r.status_code}"
                _DISCORD_LAST_ERROR = f"POST HTTP {r.status_code}: {(r.text or '')[:140]}"
        except Exception as exc:
            _DISCORD_LAST_STATUS = "network_error"
            _DISCORD_LAST_ERROR = str(exc)[:180]
            try:
                sys.stderr.write(f"[discord_worker_logs] push error: {exc}\n")
            except Exception:
                pass
        return _WORKER_SYNC_INTERVAL_SEC


def _worker_stagger_offset_seconds() -> float:
    """Deterministic 15s-spaced slot inside the 180s (3m) wall-clock cycle: Worker-1=:15s .. Worker-11=:165s (Trackly-Core owns :00s)."""
    env_off = (os.getenv("WORKER_LOG_SLOT_OFFSET_SEC") or "").strip()
    if env_off.isdigit():
        return float(max(15, min(165, int(env_off))))
    m = re.search(r"(\d+)", WORKER_NAME)
    idx = int(m.group(1)) if m else (abs(hash(WORKER_NAME)) % 11 + 1)
    return float(((idx - 1) % 11 + 1) * 15)


def _seconds_until_next_wall_slot(period_sec: float = _WORKER_SYNC_INTERVAL_SEC, offset_sec: float = 15.0, min_sleep: float = 5.0) -> float:
    """Computes exact seconds until this worker's deterministic wall-clock slot (zero collisions across workers + Trackly-Core)."""
    now = time.time()
    p_sec = max(60.0, float(period_sec or 180.0))
    off = float(offset_sec or 15.0) % p_sec
    cycle_start = math.floor(now / p_sec) * p_sec
    target = cycle_start + off
    if target <= now + min_sleep:
        target += p_sec
    return max(min_sleep, target - now)


async def _discord_worker_logs_loop():
    wake_ev = _get_discord_wake_event()
    slot_off = _worker_stagger_offset_seconds()
    # Fast staggered boot push (Worker-1=+8s, Worker-2=+12s .. Worker-11=+48s) so Discord updates immediately with zero burst,
    # then lock onto exact 180s wall-clock slot (:15s..:165s) forever!
    m_idx = re.search(r"(\d+)", WORKER_NAME)
    w_num = int(m_idx.group(1)) if m_idx else 1
    boot_stagger = float(4 + ((w_num - 1) % 11 + 1) * 4)
    logger.info("[LOG-SCHED] Independent Discord sync armed | boot_push_in=%.0fs | wall_slot=+%02d:%02ds every 3m", boot_stagger, int(slot_off)//60, int(slot_off)%60)
    try:
        await asyncio.wait_for(wake_ev.wait(), timeout=boot_stagger)
        wake_ev.clear()
    except asyncio.TimeoutError:
        pass
    async with httpx.AsyncClient(timeout=20.0) as cli:
        await _push_worker_logs_once(cli, force=True)
        while True:
            wall_wait = _seconds_until_next_wall_slot(_WORKER_SYNC_INTERVAL_SEC, slot_off, min_sleep=15.0)
            if _WORKER_RATE_LIMIT_UNTIL > time.monotonic():
                wait_s = max(wall_wait, _WORKER_RATE_LIMIT_UNTIL - time.monotonic())
            else:
                wait_s = wall_wait
            wait_s = max(15.0, min(610.0, wait_s))
            try:
                await asyncio.wait_for(wake_ev.wait(), timeout=wait_s)
                wake_ev.clear()
                await _push_worker_logs_once(cli, force=True)
            except asyncio.TimeoutError:
                await _push_worker_logs_once(cli, force=False)


@asynccontextmanager
async def _worker_lifespan(_app: FastAPI):
    global _DISCORD_SYNC_TASK, _BG_TASKS
    try:
        _loop = asyncio.get_running_loop()
        _orig_exc_handler = _loop.get_exception_handler()
        def _quiet_pw_exc_handler(loop, context):
            exc = context.get("exception")
            if isinstance(exc, asyncio.InvalidStateError) and "Connection.run" in str(context.get("future") or ""):
                return
            if _orig_exc_handler:
                _orig_exc_handler(loop, context)
            else:
                loop.default_exception_handler(context)
        _loop.set_exception_handler(_quiet_pw_exc_handler)
    except Exception:
        pass
    logger.info(
        "[BOOT] Trackly Render Worker LIVE | worker=%s | auth=%s | hf_s3=%s | logs_push=%s | discord_logs=%s | max_queue=%s | watchdog=%.0fs | ram_guard=%.0fMB | idle_close=%.0fs",
        WORKER_NAME,
        bool(RENDER_WORKER_API),
        bool(HF_ENDPOINT and HF_KEY_ID and HF_SECRET_KEY),
        bool(_TRACKLY_LOGS_URL),
        _DISCORD_LOGS_ENABLED,
        _MAX_PENDING_QUEUE,
        _CAPTURE_WATCHDOG_SEC,
        _RAM_RECYCLE_MB,
        _IDLE_CLOSE_SECONDS,
    )
    _BG_TASKS = [
        asyncio.create_task(_idle_browser_reaper_loop()),
        asyncio.create_task(_worker_logs_forwarder_loop()),
    ]
    if _DISCORD_LOGS_ENABLED:
        _DISCORD_SYNC_TASK = asyncio.create_task(_discord_worker_logs_loop())
        _BG_TASKS.append(_DISCORD_SYNC_TASK)
    try:
        yield
    finally:
        for t in list(_BG_TASKS):
            if t and not t.done():
                t.cancel()
        if _BG_TASKS:
            await asyncio.gather(*_BG_TASKS, return_exceptions=True)
        _BG_TASKS = []
        logger.info("[SHUTDOWN] Closing warm Chromium browser & HTTP client cleanly...")
        await _close_warm_browser()
        try:
            if _HTTP_CLIENT is not None and not _HTTP_CLIENT.is_closed:
                await _HTTP_CLIENT.aclose()
                globals()["_HTTP_CLIENT"] = None
        except Exception:
            pass

app.router.lifespan_context = _worker_lifespan


def _parse_hf_endpoint_worker(raw_endpoint: str, explicit_bucket: str = "") -> Tuple[str, str, str]:
    ep = (raw_endpoint or "").strip().rstrip("/")
    bkt = (explicit_bucket or "").strip().strip("/")
    if not ep:
        return "", "", bkt or "trackly"
    if not ep.startswith(("http://", "https://")):
        ep = f"https://{ep}"
    p = urlparse(ep)
    netloc = (p.netloc or "").strip()
    if not netloc:
        return "", "", bkt or "trackly"
    host_only = (p.hostname or "").lower()
    segs = [s for s in (p.path or "").split("/") if s]
    if host_only == "s3.hf.co":
        if len(segs) >= 2:
            prefix = f"/{segs[0]}"
            bkt = bkt or segs[1]
        elif len(segs) == 1:
            prefix = f"/{segs[0]}"
        else:
            prefix = ""
    else:
        prefix = ""
        if len(segs) >= 1 and not bkt:
            bkt = segs[0]
    return f"{p.scheme or 'https'}://{netloc}", prefix, (bkt or "trackly")


def _hf_hmac(key: bytes, msg: str) -> bytes:
    return hmac.new(key, msg.encode("utf-8"), hashlib.sha256).digest()


def _hf_signing_key(secret_key: str, date_stamp: str) -> bytes:
    k_date = _hf_hmac(("AWS4" + secret_key).encode("utf-8"), date_stamp)
    k_region = _hf_hmac(k_date, HF_REGION)
    k_service = _hf_hmac(k_region, HF_SERVICE)
    return _hf_hmac(k_service, "aws4_request")


_HF_RATE_LIMIT_UNTIL: float = 0.0
_HF_UPLOAD_SEM: Optional[asyncio.Semaphore] = None


def _get_hf_upload_sem() -> asyncio.Semaphore:
    global _HF_UPLOAD_SEM
    if _HF_UPLOAD_SEM is None:
        _HF_UPLOAD_SEM = asyncio.Semaphore(2)
    return _HF_UPLOAD_SEM


def _parse_hf_retry_after(resp: httpx.Response, default_sec: float = 2.0) -> float:
    raw = (resp.headers.get("Retry-After") or "").strip()
    if raw:
        try:
            return max(1.0, min(60.0, float(raw)))
        except Exception:
            pass
    # Parse Hugging Face RateLimit header: "api";r=0;t=42
    rl = (resp.headers.get("RateLimit") or "").strip()
    if rl:
        m_t = re.search(r";\s*t=(\d+)", rl)
        m_r = re.search(r";\s*r=(\d+)", rl)
        if m_r and int(m_r.group(1)) <= 2 and m_t:
            return max(1.0, min(60.0, float(m_t.group(1)) + 0.5))
    return default_sec


def _update_hf_rate_limit_state(resp: httpx.Response) -> None:
    global _HF_RATE_LIMIT_UNTIL
    try:
        if resp.status_code in (429, 503):
            wait_s = _parse_hf_retry_after(resp, default_sec=4.0)
            _HF_RATE_LIMIT_UNTIL = max(_HF_RATE_LIMIT_UNTIL, time.monotonic() + wait_s)
            return
        rl = (resp.headers.get("RateLimit") or "").strip()
        if rl:
            m_r = re.search(r";\s*r=(\d+)", rl)
            m_t = re.search(r";\s*t=(\d+)", rl)
            if m_r and int(m_r.group(1)) <= 5 and m_t:
                _HF_RATE_LIMIT_UNTIL = max(_HF_RATE_LIMIT_UNTIL, time.monotonic() + min(15.0, float(m_t.group(1)) * 0.25))
    except Exception:
        pass


def _downscale_jpeg_sync(raw_b: bytes, max_bytes: int = 380_000) -> bytes:
    """Iteratively downscales/compresses JPEG bytes so fallback base64 ALWAYS fits safely under Render bandwidth guard."""
    if not raw_b or len(raw_b) <= max_bytes:
        return raw_b
    from PIL import Image as _PILImage
    import io as _io
    _im = _PILImage.open(_io.BytesIO(raw_b)).convert("RGB")
    for max_w, max_h, qual in (
        (600, 10000, 56),
        (520, 8000, 46),
        (460, 6500, 38),
        (400, 5000, 32),
        (360, 3600, 28),
    ):
        work = _im.copy()
        if work.width > max_w or work.height > max_h:
            work.thumbnail((max_w, max_h))
        buf = _io.BytesIO()
        work.save(buf, format="JPEG", quality=qual, optimize=True)
        out_b = buf.getvalue()
        if len(out_b) <= max_bytes:
            return out_b
    return out_b


def _is_valid_hf_presigned_url(u: str) -> bool:
    s = (u or "").strip()
    if not s.startswith("https://"):
        return False
    try:
        host = (urlparse(s).hostname or "").lower()
        return host == "s3.hf.co" or host.endswith(".s3.hf.co")
    except Exception:
        return False


async def _upload_via_presigned_put(
    img_bytes: bytes,
    presigned_put_url: str,
    presigned_get_url: str,
) -> Tuple[str, str]:
    """Uploads snapshot directly to HF S3 using a short-lived SigV4 presigned PUT URL minted by Trackly Core (zero secrets on worker)."""
    if not img_bytes:
        return "", "empty_image"
    if not (_is_valid_hf_presigned_url(presigned_put_url) and _is_valid_hf_presigned_url(presigned_get_url)):
        return "", "hf_invalid_presigned_url"
    if len(img_bytes) > HF_MAX_FILE_BYTES:
        return "", "hf_size_limit"

    global _HF_RATE_LIMIT_UNTIL
    client = _get_http_client()
    async with _get_hf_upload_sem():
        now_m = time.monotonic()
        if _HF_RATE_LIMIT_UNTIL > now_m:
            wait_s = min(10.0, _HF_RATE_LIMIT_UNTIL - now_m)
            if wait_s > 0.05:
                logger.info("[HF-S3-RL] Pacing presigned PUT by %.1fs to respect HF rate limit", wait_s)
                await asyncio.sleep(wait_s)
        for attempt in range(3):
            try:
                resp = await client.put(
                    presigned_put_url,
                    headers={"Content-Type": "image/jpeg"},
                    content=img_bytes,
                )
                _update_hf_rate_limit_state(resp)
                if resp.status_code in (200, 201, 204):
                    logger.info("[HF-S3-OK] presigned PUT uploaded (%.1fKB) -> HF S3 (7d signed URL)", len(img_bytes) / 1024.0)
                    return presigned_get_url, ""
                if resp.status_code in (429, 503) and attempt < 2:
                    wait_s = _parse_hf_retry_after(resp, default_sec=1.5 * (attempt + 1))
                    logger.warning("[HF-S3-RL] presigned PUT HTTP %s (attempt=%d) — backing off %.1fs", resp.status_code, attempt + 1, wait_s)
                    await asyncio.sleep(min(12.0, wait_s + random.uniform(0.2, 0.8)))
                    continue
                if resp.status_code in (500, 502, 504) and attempt < 2:
                    await asyncio.sleep(1.2 * (attempt + 1))
                    continue
                err_code = f"hf_presigned_http_{resp.status_code}"
                logger.warning("[HF-S3-ERR] presigned PUT attempt=%d status=%s body=%r", attempt + 1, resp.status_code, (resp.text or "")[:160])
                return "", err_code
            except Exception as exc:
                err_code = f"hf_presigned_{type(exc).__name__}"
                logger.warning("[HF-S3-ERR] presigned PUT attempt=%d %s: %s", attempt + 1, type(exc).__name__, str(exc)[:140])
                if attempt < 1:
                    await asyncio.sleep(0.8)
                else:
                    return "", err_code
    return "", "hf_presigned_failed"


async def _upload_to_hf_s3(
    img_bytes: bytes,
    hf_endpoint: str,
    hf_key_id: str,
    hf_secret_key: str,
    hf_bucket: str = "",
) -> Tuple[str, str]:
    """
    Uploads snapshot directly to Hugging Face 100GB S3 Storage Bucket (path-style SigV4, us-east-1),
    sharded under `snapshots/YYYY/MM/DD/<2-hex>/RW-...jpg` (<10,000 files/folder),
    and returns `(signed_url, error_code)`.
    """
    from urllib.parse import quote as _quote
    if not img_bytes:
        return "", "empty_image"
    if not (hf_endpoint and hf_key_id and hf_secret_key):
        logger.warning("[HF-S3-ERR] hf_not_configured (missing HF_ENDPOINT/HF_KEY_ID/HF_SECRET_KEY)")
        return "", "hf_not_configured"
    if len(img_bytes) > HF_MAX_FILE_BYTES:
        logger.warning("[HF-S3-ERR] Snapshot %d bytes exceeds 50 MiB cap", len(img_bytes))
        return "", "hf_size_limit"

    origin, prefix, bucket = _parse_hf_endpoint_worker(hf_endpoint, hf_bucket)
    if not (origin and bucket):
        return "", "hf_invalid_endpoint"

    now_utc = datetime.now(timezone.utc)
    sha256_hex = hashlib.sha256(img_bytes).hexdigest()
    stamp = datetime.now(IST_OFFSET).strftime("%Y%m%d-%H%M%S")
    fname = f"RW-{stamp}-{sha256_hex[:10]}.jpg"
    object_key = f"snapshots/{now_utc.strftime('%Y/%m/%d')}/{sha256_hex[:2]}/{fname}"
    canonical_uri = _quote(f"{prefix}/{bucket}/{object_key}", safe="/-_.~")
    host = urlparse(origin).netloc

    client = _get_http_client()
    for attempt in range(3):
        try:
            t_now = datetime.now(timezone.utc)
            amz_date = t_now.strftime("%Y%m%dT%H%M%SZ")
            date_stamp = t_now.strftime("%Y%m%d")
            cred_scope = f"{date_stamp}/{HF_REGION}/{HF_SERVICE}/aws4_request"
            canonical_headers = (
                f"content-type:image/jpeg\n"
                f"host:{host}\n"
                f"x-amz-content-sha256:{sha256_hex}\n"
                f"x-amz-date:{amz_date}\n"
            )
            signed_headers = "content-type;host;x-amz-content-sha256;x-amz-date"
            canonical_req = "\n".join([
                "PUT", canonical_uri, "", canonical_headers, signed_headers, sha256_hex
            ])
            sts = "\n".join([
                "AWS4-HMAC-SHA256", amz_date, cred_scope,
                hashlib.sha256(canonical_req.encode("utf-8")).hexdigest()
            ])
            sig = hmac.new(_hf_signing_key(hf_secret_key, date_stamp), sts.encode("utf-8"), hashlib.sha256).hexdigest()
            headers = {
                "Content-Type": "image/jpeg",
                "x-amz-date": amz_date,
                "x-amz-content-sha256": sha256_hex,
                "Authorization": f"AWS4-HMAC-SHA256 Credential={hf_key_id}/{cred_scope}, SignedHeaders={signed_headers}, Signature={sig}",
            }
            now_m = time.monotonic()
            if _HF_RATE_LIMIT_UNTIL > now_m:
                await asyncio.sleep(min(10.0, _HF_RATE_LIMIT_UNTIL - now_m))
            async with _get_hf_upload_sem():
                resp = await client.put(f"{origin}{canonical_uri}", headers=headers, content=img_bytes)
            _update_hf_rate_limit_state(resp)
            if resp.status_code in (503, 429) and attempt < 2:
                wait_s = _parse_hf_retry_after(resp, default_sec=1.5 * (attempt + 1))
                logger.warning("[HF-S3-RL] direct PUT HTTP %s (attempt=%d) — backing off %.1fs", resp.status_code, attempt + 1, wait_s)
                await asyncio.sleep(min(12.0, wait_s + random.uniform(0.2, 0.8)))
                continue
            if resp.status_code in (200, 201, 204):
                # Generate 7-day (604,800s) SigV4 presigned GET URL
                p_params = sorted([
                    ("X-Amz-Algorithm", "AWS4-HMAC-SHA256"),
                    ("X-Amz-Credential", f"{hf_key_id}/{cred_scope}"),
                    ("X-Amz-Date", amz_date),
                    ("X-Amz-Expires", str(HF_PRESIGN_MAX_SECONDS)),
                    ("X-Amz-SignedHeaders", "host"),
                ])
                c_qs = "&".join(f"{_quote(k, safe='-_.~')}={_quote(v, safe='-_.~')}" for k, v in p_params)
                p_req = "\n".join(["GET", canonical_uri, c_qs, f"host:{host}\n", "host", "UNSIGNED-PAYLOAD"])
                p_sts = "\n".join(["AWS4-HMAC-SHA256", amz_date, cred_scope, hashlib.sha256(p_req.encode("utf-8")).hexdigest()])
                p_sig = hmac.new(_hf_signing_key(hf_secret_key, date_stamp), p_sts.encode("utf-8"), hashlib.sha256).hexdigest()
                signed_url = f"{origin}{canonical_uri}?{c_qs}&X-Amz-Signature={p_sig}"
                logger.info("[HF-S3-OK] uploaded %s (%.1fKB) -> bucket=%s (7d presigned)", object_key, len(img_bytes) / 1024.0, bucket)
                return signed_url, ""
            err_code = f"hf_http_{resp.status_code}"
            logger.warning("[HF-S3-ERR] attempt=%d status=%s bucket=%s body=%r", attempt + 1, resp.status_code, bucket, (resp.text or "")[:160])
            if resp.status_code in (500, 502, 504) and attempt < 2:
                await asyncio.sleep(1.2)
                continue
            return "", err_code
        except Exception as exc:
            err_code = f"hf_{type(exc).__name__}"
            logger.warning("[HF-S3-ERR] attempt=%d %s: %s", attempt + 1, type(exc).__name__, str(exc)[:140])
            if attempt < 1:
                await asyncio.sleep(0.8)
            else:
                return "", err_code
    return "", "hf_upload_failed"


@app.get("/health")
async def health():
    ram_mb = _get_container_ram_mb()
    busy = _BROWSER_LOCK.locked()
    return JSONResponse({
        "ok": True,
        "worker": WORKER_NAME,
        "ram_mb": ram_mb,
        "ram_limit_mb": 512,
        "pending_queue": _PENDING_QUEUE,
        "max_pending_queue": _MAX_PENDING_QUEUE,
        "browser_busy": busy,
        "logs_enabled": bool(globals().get("WORKER_LOGS_ENABLED", True)),
        "session_tx_mb": round(_SESSION_TX_BYTES / 1048576.0, 2),
    })


_WORKER_LOGS_RING: deque = deque(maxlen=2500)
_WORKER_LOG_SEQ = 0

class _WorkerRingHandler(logging.Handler):
    def emit(self, record: logging.LogRecord) -> None:
        global _WORKER_LOG_SEQ
        try:
            if not globals().get("WORKER_LOGS_ENABLED", True):
                return
            _WORKER_LOG_SEQ += 1
            msg = _mask_worker_secrets(self.format(record)[:2000])
            msg = re.sub(r"(cookie|password|secret|api_key|token)\s*[:=]\s*[^\s;,&\"']+", r"\1=[REDACTED]", msg, flags=re.I)
            _WORKER_LOGS_RING.append({
                "id": _WORKER_LOG_SEQ,
                "timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                "ts_epoch": round(record.created, 3),
                "source": WORKER_NAME,
                "level": record.levelname.upper(),
                "logger": record.name,
                "message": msg,
            })
        except Exception:
            pass

_ring_handler = _WorkerRingHandler()
_ring_handler.setFormatter(logging.Formatter("%(message)s"))
logging.getLogger().addHandler(_ring_handler)

_WORKER_LOGS_HTML = """<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Worker Live Logs</title><style>*{box-sizing:border-box}body{margin:0;background:#0b1120;color:#e2e8f0;font-family:-apple-system,BlinkMacSystemFont,Segoe UI,Inter,sans-serif;height:100dvh;display:flex;flex-direction:column}.bar{display:flex;align-items:center;gap:8px;padding:10px 14px;background:#111827;border-bottom:1px solid #1f2937;flex-wrap:wrap}.title{font-weight:800;font-size:14px;color:#fff;margin-right:auto}.ctrl{background:#1e293b;color:#f8fafc;border:1px solid #334155;border-radius:8px;padding:6px 10px;font-size:12px}.btn{background:#2563eb;color:#fff;border:0;border-radius:8px;padding:6px 12px;font-size:12px;font-weight:700;cursor:pointer}.btn.sec{background:#1e293b;color:#cbd5e1;border:1px solid #334155}.btn.red{background:#991b1b;color:#fee2e2}#auth-box{display:none;margin:36px auto;padding:20px;max-width:420px;width:calc(100% - 28px);background:#111827;border:1px solid #1f2937;border-radius:12px}#auth-box h3{margin:0 0 8px;font-size:15px}#auth-box p{margin:0 0 12px;font-size:12px;color:#94a3b8;line-height:1.45}#box{flex:1;overflow-y:auto;padding:10px 14px;font-family:ui-monospace,Menlo,Consolas,monospace;font-size:12px;line-height:1.55}.row{display:flex;gap:8px;padding:2px 6px;border-bottom:1px solid rgba(30,41,59,.45);word-break:break-word}.ts{color:#64748b;white-space:nowrap}.src{color:#38bdf8;font-weight:700;white-space:nowrap}.lvl{font-weight:700;min-width:56px}.INFO{color:#4ade80}.WARNING{color:#fbbf24}.ERROR,.CRITICAL{color:#f87171}.msg{flex:1;white-space:pre-wrap}</style></head><body><div class="bar"><span class="title" id="t">Render Worker Live Logs</span><select id="lvl" class="ctrl"><option value="ALL">ALL</option><option value="INFO">INFO</option><option value="WARNING">WARNING</option><option value="ERROR">ERROR</option></select><input id="q" class="ctrl" placeholder="Search..." /><button class="btn" onclick="dlJson()">JSON</button><button class="btn sec" onclick="load()">Refresh</button><button class="btn red" onclick="clearLogs()">Clear</button></div><div id="auth-box"><h3>Enter Worker Token</h3><p>This worker protects logs with <code>RENDER_WORKER_API</code>. Enter it below to view logs live, or view all worker logs together in Trackly <strong>/logs</strong>.</p><input id="tok-in" class="ctrl" type="password" placeholder="RENDER_WORKER_API token" style="width:100%;margin-bottom:10px" /><button class="btn" style="width:100%" onclick="saveTok()">Unlock Logs</button><div id="auth-err" style="margin-top:8px;font-size:12px;color:#f87171"></div></div><div id="box">Loading...</div><script>let _tok=new URLSearchParams(location.search).get("token")||"";if(_tok&&history.replaceState){history.replaceState(null,"",location.pathname);}function esc(s){return String(s==null?"":s).replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;");}function authHdrs(){return _tok?{Authorization:"Bearer "+_tok}:{};}function saveTok(){_tok=(document.getElementById("tok-in").value||"").trim();document.getElementById("auth-err").textContent="";load();}async function load(){try{const p=new URLSearchParams({level:document.getElementById("lvl").value,search:document.getElementById("q").value.trim(),limit:"800"});const r=await fetch("/api/logs?"+p.toString(),{credentials:"same-origin",headers:authHdrs()});if(r.status===401){document.getElementById("auth-box").style.display="block";document.getElementById("box").innerHTML="";if(_tok)document.getElementById("auth-err").textContent="Token mismatch — check RENDER_WORKER_API on this Render service.";return;}document.getElementById("auth-box").style.display="none";if(!r.ok)throw new Error("HTTP "+r.status);const d=await r.json();document.getElementById("t").textContent=(d.service||"Render Worker")+" Logs ("+(d.returned||0)+"/"+(d.total_buffered||0)+")";const rows=d.logs||[];document.getElementById("box").innerHTML=rows.length?rows.map(e=>"<div class=row><span class=ts>"+esc(e.timestamp)+"</span><span class=src>["+esc(e.source)+"]</span><span class=\"lvl "+esc(e.level)+"\">"+esc(e.level)+"</span><span class=msg>"+esc(e.message)+"</span></div>").join(""):"No matching logs yet.";}catch(e){document.getElementById("box").textContent="Error: "+e.message;}}async function dlJson(){const r=await fetch("/api/logs/download",{credentials:"same-origin",headers:authHdrs()});if(r.status===401){document.getElementById("auth-box").style.display="block";return;}const blob=await r.blob();const a=document.createElement("a");a.href=URL.createObjectURL(blob);a.download="worker_logs.json";a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1500);setTimeout(load,250);}async function clearLogs(){if(!confirm("Clear worker logs?"))return;await fetch("/api/logs/clear",{method:"POST",headers:authHdrs()});load();}document.getElementById("lvl").onchange=load;document.getElementById("q").oninput=load;load();setInterval(load,3000);</script></body></html>"""

def _filter_worker_logs(level: str = "ALL", search: str = "", limit: int = 800):
    lvl = (level or "ALL").strip().upper()
    q = (search or "").strip().lower()
    cap = max(1, min(2500, int(limit or 800)))
    items = list(_WORKER_LOGS_RING)
    out = [
        x for x in items
        if (lvl == "ALL" or x.get("level") == lvl)
        and (not q or q in f"{x.get('source','')} {x.get('level','')} {x.get('message','')}".lower())
    ]
    return out[-cap:], len(items)

def _check_worker_logs_auth(request: Request):
    # Domain-only TRACKLY_URL allowlist (no API token required)
    allowed_hosts = _get_allowed_trackly_hosts() if "_get_allowed_trackly_hosts" in globals() else set()
    caller_raw = (
        request.headers.get("x-trackly-origin")
        or request.headers.get("origin")
        or request.headers.get("referer")
        or ""
    ).strip()
    caller_host = _extract_host_only(caller_raw) if (caller_raw and "_extract_host_only" in globals()) else ""
    if allowed_hosts and caller_host and caller_host in allowed_hosts:
        return True
    tok = _get_active_worker_token() or (os.getenv("RENDER_WORKER_API") or "").strip()
    if not tok:
        # When no token is configured, allow direct /logs & /api/logs access cleanly
        return True
    auth = (request.headers.get("authorization") or "").strip()
    cand = (
        auth[7:].strip()
        if auth.lower().startswith("bearer ")
        else (request.query_params.get("token") or request.cookies.get("worker_logs_tok") or "").strip()
    )
    if not cand:
        # Allow domainless browser access only if TRACKLY_URL isn't enforcing an origin
        return False
    return hmac.compare_digest(cand, tok)

@app.get("/api/logs")
async def api_worker_logs(request: Request, level: str = "ALL", search: str = "", limit: int = 800):
    if not _check_worker_logs_auth(request):
        return JSONResponse({"ok": False, "service": WORKER_NAME, "detail": "Unauthorized"}, status_code=401)
    rows, total = _filter_worker_logs(level=level, search=search, limit=limit)
    return JSONResponse({
        "ok": True,
        "service": WORKER_NAME,
        "generated_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "logs_enabled": bool(globals().get("WORKER_LOGS_ENABLED", True)),
        "total_buffered": total,
        "returned": len(rows),
        "logs": rows,
    }, headers={"Cache-Control": "no-store"})

@app.post("/api/logs/clear")
async def api_worker_logs_clear(request: Request):
    if not _check_worker_logs_auth(request):
        return JSONResponse({"ok": False, "service": WORKER_NAME, "detail": "Unauthorized"}, status_code=401)
    _WORKER_LOGS_RING.clear()
    logger.info("[LOGS] Worker buffer cleared")
    return JSONResponse({"ok": True, "service": WORKER_NAME, "cleared": True})

@app.get("/logs.txt")
async def download_worker_logs_txt(request: Request):
    if not _check_worker_logs_auth(request):
        return JSONResponse({"ok": False, "detail": "Unauthorized"}, status_code=401)
    rows, _ = _filter_worker_logs(limit=2500)
    body = "\n".join(f"{r['timestamp']} [{r['source']}] {r['level']} {r['message']}" for r in rows)
    return PlainTextResponse(content=body, headers={"Content-Disposition": "attachment; filename=worker_logs.txt", "Cache-Control": "no-store"})

@app.get("/api/logs/download")
async def api_worker_logs_download(request: Request, keep: int = 0):
    if not _check_worker_logs_auth(request):
        return JSONResponse({"ok": False, "service": WORKER_NAME, "detail": "Unauthorized"}, status_code=401)
    snapshot = list(_WORKER_LOGS_RING)
    drained = 0
    if keep != 1 and snapshot:
        # Remove ONLY the exact entries included in this download (new concurrent entries stay!)
        snap_ids = {id(item) for item in snapshot}
        remaining = [x for x in list(_WORKER_LOGS_RING) if id(x) not in snap_ids]
        _WORKER_LOGS_RING.clear()
        _WORKER_LOGS_RING.extend(remaining)
        drained = len(snapshot)
    return JSONResponse(
        {
            "ok": True,
            "service": WORKER_NAME,
            "total_logs": len(snapshot),
            "drained": drained,
            "logs": snapshot,
        },
        headers={
            "Content-Disposition": f'attachment; filename="{WORKER_NAME}_logs.json"',
            "Cache-Control": "no-store, no-cache, must-revalidate",
            "X-Logs-Drained": str(drained),
        },
    )


@app.post("/api/logs/config")
async def api_worker_logs_config(request: Request, payload: Dict[str, Any]):
    _verify_trackly_caller(request)
    # Worker /logs are 100% independent & always ON — ignore any disable flag from Trackly
    globals()["WORKER_LOGS_ENABLED"] = True
    new_url = str(payload.get("logs_url") or "").strip()
    if new_url.startswith(("http://", "https://")):
        globals()["_TRACKLY_LOGS_URL"] = new_url
    logger.info("[LOGS-CONFIG] independent=True always_on=True forward_url_set=%s", bool(globals().get("_TRACKLY_LOGS_URL")))
    return JSONResponse({
        "ok": True,
        "service": WORKER_NAME,
        "logs_enabled": True,
        "independent": True,
        "forwarding_configured": bool(globals().get("_TRACKLY_LOGS_URL")),
    })


@app.get("/logs")
@app.get("/logs/")
@app.get("/Logs")
@app.get("/Logs/")
async def worker_live_logs_page(request: Request, format: str = "", level: str = "ALL", search: str = "", limit: int = 800):
    accept = (request.headers.get("accept") or "").lower()
    wants_json = format.lower() == "json" or ("application/json" in accept and "text/html" not in accept)
    if wants_json:
        if not _check_worker_logs_auth(request):
            return JSONResponse({"ok": False, "service": WORKER_NAME, "detail": "Unauthorized"}, status_code=401)
        rows, total = _filter_worker_logs(level=level, search=search, limit=limit)
        return JSONResponse({
            "ok": True,
            "service": WORKER_NAME,
            "generated_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "logs_enabled": bool(globals().get("WORKER_LOGS_ENABLED", True)),
            "total_buffered": total,
            "returned": len(rows),
            "logs": rows,
        }, headers={"Cache-Control": "no-store"})
    return HTMLResponse(_WORKER_LOGS_HTML, status_code=200, headers={"Cache-Control": "no-store"})

@app.get("/api/stats")
async def stats(request: Request):
    _verify_trackly_caller(request)
    uptime_min = round((time.time() - _START_MONO) / 60.0, 2)
    active_min = round(_STATS["total_active_ms"] / 60000.0, 2)
    return {
        **_STATS,
        "total_active_minutes": active_min,
        "uptime_minutes": uptime_min,
        "warm_browser_active": bool(_PW_STATE.get("browser") and _PW_STATE["browser"].is_connected()),
        "pending_queue": _PENDING_QUEUE,
        "max_pending_queue": _MAX_PENDING_QUEUE,
        "browser_busy": _BROWSER_LOCK.locked(),
        "logs_enabled": bool(globals().get("WORKER_LOGS_ENABLED", True)),
        "ram_mb": _get_container_ram_mb(),
        "ram_limit_mb": 512,
    }


@app.post("/api/capture")
async def capture(request: Request, payload: Dict[str, Any]):
    _verify_trackly_caller(request)
    # Worker logs are 100% independent & always enabled (Trackly never turns them off).
    if isinstance(payload, dict):
        _dyn_lurl = str(payload.get("logs_url") or "").strip()
        if _dyn_lurl.startswith(("http://", "https://")):
            globals()["_TRACKLY_LOGS_URL"] = _dyn_lurl
    _req_orig = (request.headers.get("x-trackly-origin") or request.headers.get("origin") or "direct").strip()
    logger.info("[REQ-IN] /api/capture origin=%s url=%s vp=%s full=%s hf_bucket=%s ram=%.1fMB", _req_orig, str(payload.get("url") or "")[:90], payload.get("viewport", "mobile"), bool(payload.get("full_page", True)), payload.get("hf_bucket") or HF_BUCKET, _get_container_ram_mb())
    url = await _validate_url(str(payload.get("url") or ""))
    viewport_mode = str(payload.get("viewport") or ("mobile" if payload.get("mobile", True) else "desktop")).strip().lower()
    if viewport_mode not in ("mobile", "tablet", "desktop"):
        viewport_mode = "mobile"
    mobile = viewport_mode == "mobile"
    full_page = bool(payload.get("full_page", True))
    disable_js = bool(payload.get("disable_js", False))
    block_ads = bool(payload.get("block_ads", True))
    quality = max(40, min(90, int(payload.get("quality") or 70)))
    return_base64 = bool(payload.get("return_base64", False))
    # Strictly use the worker's own HF credentials from ENV (never accept secret keys over the wire)
    hf_ep = str(HF_ENDPOINT or "").strip().rstrip("/")
    hf_kid = str(HF_KEY_ID or "").strip()
    hf_sec = str(HF_SECRET_KEY or "").strip()
    hf_bkt = str(payload.get("hf_bucket") or HF_BUCKET or "trackly").strip().strip("/") or "trackly"
    cookie_str = str(payload.get("cookies") or "").strip()
    cookie_objects = payload.get("cookie_objects")
    has_cookies = bool(cookie_str or (isinstance(cookie_objects, list) and len(cookie_objects) > 0))
    is_spa = any(
        d in url.lower() for d in ("x.com", "twitter.com", "instagram.com", "threads.net", "reddit.com", "youtube.com", "tiktok.com", "linkedin.com", "facebook.com")
    )
    default_wait = 4200 if is_spa else 1100
    wait_ms = max(400, min(15000, int(payload.get("wait_ms") or default_wait)))

    global _PENDING_QUEUE
    if _PENDING_QUEUE >= _MAX_PENDING_QUEUE:
        logger.warning("[QUEUE-FULL] Rejecting %s (pending=%s/%s)", url[:80], _PENDING_QUEUE, _MAX_PENDING_QUEUE)
        return JSONResponse(
            {"ok": False, "error": "worker_busy", "pending": _PENDING_QUEUE, "max_pending": _MAX_PENDING_QUEUE},
            status_code=429,
            headers={"Retry-After": "5"},
        )

    t0 = time.time()
    _PENDING_QUEUE += 1
    try:
        async with _BROWSER_LOCK:
            if await request.is_disconnected():
                logger.info("[QUEUE-SKIP] Client disconnected before capture started for %s", url)
                raise HTTPException(status_code=499, detail="Client disconnected")
            if _get_container_ram_mb() >= _RAM_RECYCLE_MB:
                logger.info("[RAM-GUARD-PRE] RAM %.1fMB >= %dMB — recycling Chromium before capture", _get_container_ram_mb(), _RAM_RECYCLE_MB)
                await _close_warm_browser()
                gc.collect()
            context = None
            trace = []
            def _log(msg: str):
                logger.info(msg)
                trace.append(msg)

            async def _execute_capture_inner():
                nonlocal context
                browser = await _get_warm_browser()
                vw, vh = (390, 844) if viewport_mode == "mobile" else ((768, 1024) if viewport_mode == "tablet" else (1280, 800))
                ua = (
                    "Mozilla/5.0 (Linux; Android 14; Pixel 8 Pro) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.6778.135 Mobile Safari/537.36"
                    if mobile
                    else "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.6778.135 Safari/537.36"
                )
                ch_headers = {
                    "Sec-CH-UA": '"Google Chrome";v="131", "Chromium";v="131", "Not_A Brand";v="24"',
                    "Sec-CH-UA-Mobile": "?1" if mobile else "?0",
                    "Sec-CH-UA-Platform": '"Android"' if mobile else '"Windows"',
                    "Accept-Language": "en-US,en;q=0.9",
                }
                _ctx_locale, _ctx_tz = _resolve_location_profile(str(payload.get("location") or payload.get("check_from") or "Auto"))
                context = await browser.new_context(
                    viewport={"width": vw, "height": vh},
                    device_scale_factor=1.0,
                    is_mobile=mobile,
                    has_touch=(mobile or viewport_mode == "tablet"),
                    java_script_enabled=not disable_js,
                    user_agent=ua,
                    extra_http_headers=ch_headers,
                    locale=_ctx_locale,
                    timezone_id=_ctx_tz,
                )
                await context.add_init_script(STEALTH_INIT_JS)

                pw_cookies, cookies_expired_skipped = _build_playwright_cookies(url, cookie_objects, cookie_str)
                if cookies_expired_skipped:
                    logger.info("[COOKIES] Skipped %s expired cookie(s) before injection", cookies_expired_skipped)
                if pw_cookies:
                    ck_doms = sorted(set(c.get("domain", "") for c in pw_cookies))[:6]
                    logger.info("[COOKIES] Injecting %s active cookies for domains=%s", len(pw_cookies), ck_doms)
                    try:
                        await context.add_cookies(pw_cookies)
                    except Exception:
                        for ck in pw_cookies:
                            try:
                                await context.add_cookies([ck])
                            except Exception:
                                pass

                page = await context.new_page()

                async def _is_ssrf_subrequest(req_url: str) -> bool:
                    try:
                        p = urlparse(req_url)
                        if p.scheme not in ("http", "https"):
                            return False
                        h = (p.hostname or "").strip().lower()
                        if _is_obfuscated_or_local_host(h):
                            return True
                        try:
                            ipaddress.ip_address(h)
                            return _is_private_ip(h)
                        except ValueError:
                            pass
                        now_m = time.monotonic()
                        cached = _DNS_SAFE_CACHE.get(h)
                        if cached and now_m < cached[0]:
                            return not cached[1]
                        if len(_DNS_SAFE_CACHE) > 512:
                            _DNS_SAFE_CACHE.clear()
                        try:
                            infos = await asyncio.to_thread(socket.getaddrinfo, h, None, type=socket.SOCK_STREAM)
                            for info in infos:
                                ip_str = info[4][0]
                                if _is_private_ip(ip_str):
                                    _DNS_SAFE_CACHE[h] = (now_m + 60.0, False)
                                    return True
                            _DNS_SAFE_CACHE[h] = (now_m + 60.0, True)
                            return False
                        except Exception:
                            return False
                    except Exception:
                        return True

                _target_host_safe = (urlparse(url).hostname or "").strip().lower()
                if _target_host_safe:
                    _DNS_SAFE_CACHE[_target_host_safe] = (time.monotonic() + 180.0, True)

                async def _route_handler(route):
                    req_url = route.request.url
                    rtype = route.request.resource_type
                    # Block heavy non-essential resources & known ad/tracker/popunder domains FIRST (0 DNS overhead!)
                    if rtype != "document" and block_ads:
                        if rtype in ("media", "font", "websocket", "eventsource"):
                            return await route.abort()
                        low_u = req_url.lower()
                        if any(bad in low_u for bad in (
                            "doubleclick", "googlesyndication", "adservice", "popads", "propellerads",
                            "popcash", "adsterra", "exoclick", "juicyads", "trafficjunky", "monetag",
                            "histats", "yandex.ru/metrika", "mc.yandex", "onesignal.com", "pushengage",
                            "google-analytics.com", "googletagmanager.com", "facebook.net/en_us/fbevents",
                            "connect.facebook.net", "hotjar.com", "clarity.ms", "ads-twitter.com",
                            "chart.googleapis.com/chart?cht=qr", "api.qrserver.com/v1/create-qr-code",
                            "quickchart.io/qr"
                        )):
                            return await route.abort()
                    if await _is_ssrf_subrequest(req_url):
                        return await route.abort()
                    return await route.continue_()

                await page.route("**/*", _route_handler)

                trace = []


                _cap_deadline = time.monotonic() + max(25.0, _CAPTURE_WATCHDOG_SEC - 7.0)
                _log(f"[START] url={url} viewport={viewport_mode}({vw}x{vh}) full_page={full_page} cookies={len(pw_cookies)} is_spa={is_spa}")
                resp = None
                try:
                    resp = await page.goto(url, wait_until="domcontentloaded", timeout=28000)
                except Exception as _goto_exc:
                    # If HTML already committed & rendered despite a slow blocking script, continue gracefully!
                    _body_len = 0
                    try:
                        _body_len = int(await page.evaluate("() => ((document.body && document.body.innerText) || '').trim().length") or 0)
                    except Exception:
                        _body_len = 0
                    if _body_len >= 60 and (page.url or "").startswith(("http://", "https://")):
                        _log(f"[GOTO-SOFT-TIMEOUT] domcontentloaded timed out but DOM has {_body_len} chars — continuing capture ({page.url[:80]})")
                    else:
                        # Second fast attempt with wait_until="commit" (handles slow ad-heavy origins)
                        if time.monotonic() < _cap_deadline - 10.0:
                            _log(f"[GOTO-RETRY-COMMIT] domcontentloaded failed ({str(_goto_exc)[:90]}) — retrying with wait_until=commit")
                            resp = await page.goto(url, wait_until="commit", timeout=14000)
                            await page.wait_for_timeout(1800)
                        else:
                            raise
                if page.url and page.url.startswith(("http://", "https://")):
                    await _validate_url(page.url)
                _log(f"[GOTO] status={resp.status if resp else 0} landed={page.url}")

                elapsed_wait = 0
                step_ms = 850
                user_wait_ms = max(0, min(int(wait_ms or 0), 20000))
                min_wait = max(2200 if is_spa else 550, min(user_wait_ms, 15000))
                max_wait = max(user_wait_ms, 12500) if is_spa else max(user_wait_ms, 1200)
                target_scroll_steps = max(4, min(20, int(payload.get("scroll_pages") or (12 if is_spa else 4))))
                spa_max_height = 14000
                ready_len = 0
                splash_visible = False
                scroll_steps_done = 0
                while elapsed_wait < max_wait:
                    await page.wait_for_timeout(step_ms)
                    elapsed_wait += step_ms
                    # Active incremental scrolling so infinite-scroll SPAs & social feeds load 10-15+ pages cleanly
                    if not disable_js and full_page and elapsed_wait >= 1200 and scroll_steps_done < target_scroll_steps:
                        try:
                            await page.evaluate(
                                """([step, capH]) => {
                                    const vh = window.innerHeight || 800;
                                    const maxY = Math.min(Math.max(document.body ? document.body.scrollHeight : 0, document.documentElement ? document.documentElement.scrollHeight : 0), capH);
                                    const targetY = Math.min(maxY, (step + 1) * Math.round(vh * 0.92));
                                    window.scrollTo(0, targetY);
                                }""",
                                [scroll_steps_done, spa_max_height if is_spa else 24000],
                            )
                            scroll_steps_done += 1
                        except Exception:
                            pass
                    if elapsed_wait >= min_wait:
                        try:
                            st_info = await page.evaluate(
                                """() => {
                                    const txt = (document.body && document.body.innerText) ? document.body.innerText.trim() : '';
                                    const sp = document.getElementById('splash-screen');
                                    const spVis = !!(sp && window.getComputedStyle(sp).display !== 'none' && window.getComputedStyle(sp).visibility !== 'hidden');
                                    const imgs = document.querySelectorAll('main img, article img').length;
                                    return { len: txt.length, splash: spVis, imgs };
                                }"""
                            )
                            ready_len = int(st_info.get("len", 0))
                            splash_visible = bool(st_info.get("splash", False))
                            if not splash_visible and elapsed_wait >= user_wait_ms and (ready_len >= 140 or (is_spa and st_info.get("imgs", 0) >= 3 and ready_len >= 60)):
                                break
                        except Exception:
                            pass
                if not disable_js and scroll_steps_done > 0:
                    try:
                        await page.evaluate("() => window.scrollTo(0, 0)")
                        await page.wait_for_timeout(250)
                    except Exception:
                        pass
                _log(f"[HYDRATE] waited={elapsed_wait}ms scrolls={scroll_steps_done} text_len={ready_len} splash={splash_visible} ram={_get_container_ram_mb()}MB")

                is_instagram = "instagram.com" in (page.url or url).lower()
                if not disable_js:
                    if is_instagram:
                        # SAFE ZERO-CRASH INSTAGRAM HANDLER: Native Playwright clicks ONLY (never hide React root nodes -> zero white screen!)
                        ig_dismissed = []
                        for _attempt in range(3):
                            clicked_this_round = False
                            for _sel in (
                                'button:has-text("Decline optional cookies")',
                                'button:has-text("Allow all cookies")',
                                'button:has-text("Only allow essential cookies")',
                                'button:has-text("Not now")',
                                '[role="button"]:has-text("Not now")',
                                'div:text-is("Not now")',
                                'span:text-is("Not now")',
                                'button:has-text("Not Now")',
                                '[role="button"]:has-text("Not Now")',
                                'button:has-text("Continue on web")',
                                'button[aria-label="Close"]',
                                '[role="button"][aria-label="Close"]',
                                'svg[aria-label="Close"]',
                                '[role="dialog"] button:has(svg)',
                            ):
                                try:
                                    loc = page.locator(_sel).first
                                    if await loc.is_visible(timeout=700):
                                        await loc.click(timeout=1500, force=True)
                                        ig_dismissed.append(_sel)
                                        clicked_this_round = True
                                        await page.wait_for_timeout(1200)
                                        break
                                except Exception:
                                    pass
                            if not clicked_this_round:
                                try:
                                    has_save_modal = await page.evaluate("() => (document.body && document.body.innerText || '').toLowerCase().includes('save your login info')")
                                    if has_save_modal:
                                        await page.keyboard.press("Escape")
                                        await page.wait_for_timeout(600)
                                        await page.mouse.click(vw - 34, 62)
                                        ig_dismissed.append("close_dialog_x")
                                        await page.wait_for_timeout(1200)
                                except Exception:
                                    pass
                            if "/accounts/onetap" in (page.url or "").lower():
                                _log(f"[IG-ONETAP] Navigating back to target {url}")
                                resp = await page.goto(url, wait_until="domcontentloaded", timeout=22000)
                                if page.url and page.url.startswith(("http://", "https://")):
                                    await _validate_url(page.url)
                                await page.wait_for_timeout(2200)
                            else:
                                break
                        _log(f"[IG-SAFE-CLEAN] native_clicked={ig_dismissed} landed={page.url}")
                        await page.evaluate(EAGER_IMG_JS, 14000)
                        scroll_h = await page.evaluate("() => Math.max(document.body ? document.body.scrollHeight : 0, document.documentElement ? document.documentElement.scrollHeight : 0)")
                        _log(f"[IG-SCROLL] scroll_height={scroll_h}px")
                    else:
                        if "reddit.com" in (page.url or url).lower():
                            # Dismiss "View in Reddit app" / xpromo bottom sheet (including Shadow DOM!)
                            rd_clicks = []
                            for _rsel in (
                                'button:has-text("Continue")',
                                'button[aria-label="Close"]',
                                'xpromo-app-selector button:has-text("Continue")',
                                'xpromo-bottom-sheet button[aria-label="Close"]',
                                'button:has-text("Use App") ~ button',
                            ):
                                try:
                                    loc = page.locator(_rsel).first
                                    if await loc.is_visible(timeout=350):
                                        await loc.click(timeout=900)
                                        rd_clicks.append(_rsel)
                                        await page.wait_for_timeout(300)
                                        break
                                except Exception:
                                    pass
                            try:
                                rd_hidden = await page.evaluate("""() => {
                                    let hidden = 0;
                                    const hideSel = 'xpromo-app-selector, xpromo-bottom-sheet, xpromo-nsfw-blocking-modal-desktop, shreddit-app-upsell, shreddit-async-loader[bundlename*="xpromo"], [slot="xpromo"], .XPromoPopup, [data-testid="xpromo-bottom-sheet"], #xpromo-bottom-sheet';
                                    const st = document.createElement('style');
                                    st.textContent = hideSel + ' { display: none !important; visibility: hidden !important; opacity: 0 !important; pointer-events: none !important; } body, html { overflow: auto !important; position: static !important; }';
                                    (document.head || document.documentElement).appendChild(st);
                                    const killShadow = (root) => {
                                        if (!root || !root.querySelectorAll) return;
                                        root.querySelectorAll(hideSel).forEach(el => { el.style.setProperty('display', 'none', 'important'); hidden++; });
                                        root.querySelectorAll('*').forEach(el => {
                                            if (el.shadowRoot) {
                                                el.shadowRoot.querySelectorAll('button, [role="button"]').forEach(b => {
                                                    const txt = ((b.innerText || b.getAttribute('aria-label') || '') + '').trim().toLowerCase();
                                                    if (txt === 'close' || txt === 'continue' || txt === '×' || txt === 'x' || txt.includes('continue in browser') || txt.includes('not now')) {
                                                        try { b.click(); } catch(e) {}
                                                    }
                                                });
                                                killShadow(el.shadowRoot);
                                            }
                                        });
                                    };
                                    killShadow(document);
                                    return hidden;
                                }""")
                                _log(f"[REDDIT-XPROMO] clicked={rd_clicks} hidden={rd_hidden}")
                            except Exception:
                                pass
                        c1 = await page.evaluate(CLEAN_OVERLAYS_AND_QR_JS)
                        _log(f"[CLEAN-1] clicked={c1.get('clicked', [])[:6]} hidden={c1.get('hidden', 0)} onetap={c1.get('onetap', False)}")
                        if time.monotonic() < _cap_deadline - 12.0:
                            await page.evaluate(EAGER_IMG_JS, 15500 if is_spa else 32000)
                            if (c1.get('hidden', 0) or 0) > 0 and time.monotonic() < _cap_deadline - 10.0:
                                c2 = await page.evaluate(CLEAN_OVERLAYS_AND_QR_JS)
                                _c2_h = c2.get('hidden', 0)
                            else:
                                _c2_h = 0
                            scroll_h = await page.evaluate("() => Math.max(document.body ? document.body.scrollHeight : 0, document.documentElement ? document.documentElement.scrollHeight : 0)")
                            _log(f"[SCROLL+CLEAN-2] scroll_height={scroll_h}px hidden={_c2_h}")

                title = (await page.title()) or ""
                text = await page.evaluate("() => (document.body && document.body.innerText) ? document.body.innerText : ''")
                # Mobile-safe full-length ceiling (14,500px default, 15,500px hard cap — safely under Android/iOS GPU texture 16,384px limit)
                max_allowed_h = max(4000, min(15500, int(payload.get("max_height") or 14500)))
                if not disable_js and full_page and time.monotonic() < _cap_deadline - 11.0:
                    try:
                        prev_h = 0
                        for _scroll_pass in range(4):
                            if time.monotonic() >= _cap_deadline - 10.0:
                                break
                            cur_h = int(await page.evaluate("() => Math.max(document.body ? document.body.scrollHeight : 0, document.documentElement ? document.documentElement.scrollHeight : 0)") or vh)
                            if cur_h >= 28000 or (cur_h == prev_h and _scroll_pass >= 1):
                                break
                            prev_h = cur_h
                            await page.evaluate("(y) => window.scrollTo(0, y)", min(cur_h, 28000))
                            await page.wait_for_timeout(150)
                        await page.evaluate("() => window.scrollTo(0, 0)")
                        await page.wait_for_timeout(120)
                    except Exception:
                        pass
                doc_h_raw = int(await page.evaluate("() => Math.max(document.body ? document.body.scrollHeight : 900, document.documentElement ? document.documentElement.scrollHeight : 900)") or vh)
                eff_quality = (
                    min(quality, 40) if doc_h_raw > 20000
                    else (min(quality, 46) if doc_h_raw > 12000 else (min(quality, 56) if doc_h_raw > 5000 else min(quality, 70)))
                )
                shot_kwargs: Dict[str, Any] = {
                    "type": "jpeg",
                    "quality": eff_quality,
                    "scale": "css",
                    "animations": "disabled",
                    "caret": "hide",
                    "style": FAST_SCREENSHOT_CSS,
                }
                captured_h = doc_h_raw
                truncated = False
                if full_page:
                    shot_kwargs["full_page"] = True
                    if doc_h_raw > max_allowed_h:
                        # Capture 100% of ultra-tall pages (up to 32,000px) in slices & proportionally downscale to mobile-safe height!
                        _target_total_h = min(doc_h_raw, 32000)
                        _slice_h = min(max_allowed_h, 13000)
                        _slices_imgs = []
                        try:
                            from PIL import Image as _PilImg
                            import io as _io
                            _y = 0
                            _s_idx = 0
                            while _y < _target_total_h and _s_idx < 3 and time.monotonic() < _cap_deadline - 4.0:
                                _h = min(_slice_h, _target_total_h - _y)
                                if _s_idx == 1 and not disable_js:
                                    try:
                                        await page.evaluate("""() => {
                                            for (const el of document.querySelectorAll('*')) {
                                                const cs = getComputedStyle(el);
                                                if (cs.position === 'fixed' || cs.position === 'sticky') {
                                                    el.dataset._rwOrigVis = el.style.visibility || '';
                                                    el.style.visibility = 'hidden';
                                                }
                                            }
                                        }""")
                                    except Exception:
                                        pass
                                _sk = dict(shot_kwargs)
                                _sk["clip"] = {"x": 0, "y": _y, "width": vw, "height": _h}
                                _sb = await page.screenshot(**_sk)
                                _slices_imgs.append(_PilImg.open(_io.BytesIO(_sb)).convert("RGB"))
                                _y += _h
                                _s_idx += 1
                            if len(_slices_imgs) >= 2:
                                _sw = _slices_imgs[0].width
                                _sh = sum(im.height for im in _slices_imgs)
                                _canvas = _PilImg.new("RGB", (_sw, _sh), (255, 255, 255))
                                _cy = 0
                                for im in _slices_imgs:
                                    _canvas.paste(im, (0, _cy))
                                    _cy += im.height
                                    im.close()
                                if _sh > max_allowed_h:
                                    _ratio = max_allowed_h / float(_sh)
                                    _nw = max(320, int(round(_sw * _ratio)))
                                    _canvas = _canvas.resize((_nw, max_allowed_h), _PilImg.Resampling.LANCZOS)
                                _buf = _io.BytesIO()
                                _canvas.save(_buf, format="JPEG", quality=max(42, eff_quality), optimize=True)
                                _canvas.close()
                                img_bytes = _buf.getvalue()
                                captured_h = _target_total_h
                                truncated = doc_h_raw > 32000
                            elif len(_slices_imgs) == 1:
                                _buf = _io.BytesIO()
                                _slices_imgs[0].save(_buf, format="JPEG", quality=eff_quality, optimize=True)
                                _slices_imgs[0].close()
                                img_bytes = _buf.getvalue()
                                captured_h = min(doc_h_raw, _slice_h)
                                truncated = doc_h_raw > _slice_h
                            else:
                                shot_kwargs["clip"] = {"x": 0, "y": 0, "width": vw, "height": max_allowed_h}
                                img_bytes = await page.screenshot(**shot_kwargs)
                                captured_h = max_allowed_h
                                truncated = True
                        except Exception as _st_exc:
                            _log(f"[SLICE-FALLBACK] {_st_exc}")
                            shot_kwargs["clip"] = {"x": 0, "y": 0, "width": vw, "height": max_allowed_h}
                            img_bytes = await page.screenshot(**shot_kwargs)
                            captured_h = max_allowed_h
                            truncated = True
                    else:
                        img_bytes = await page.screenshot(**shot_kwargs)
                else:
                    captured_h = vh
                    img_bytes = await page.screenshot(**shot_kwargs)
                # Anti-Splash-Screen Retry (e.g. 7.5KB Instagram "from Meta" splash screen)
                if is_spa and len(img_bytes) < 13000:
                    _log(f"[SPLASH-RETRY] Tiny shot ({len(img_bytes)}B) on SPA — waiting 3.5s for hydration...")
                    await page.wait_for_timeout(3500)
                    if not disable_js:
                        if not is_instagram:
                            await page.evaluate(CLEAN_OVERLAYS_AND_QR_JS)
                        await page.evaluate(EAGER_IMG_JS, max_allowed_h)
                    text = await page.evaluate("() => (document.body && document.body.innerText) ? document.body.innerText : ''")
                    img_bytes = await page.screenshot(**shot_kwargs)
                http_status = resp.status if resp else 200
                final_url = page.url
                if final_url and final_url.startswith(("http://", "https://")):
                    await _validate_url(final_url)
                ram_now = _get_container_ram_mb()
                global _SESSION_TX_BYTES
                _SESSION_TX_BYTES += len(img_bytes)
                _log(f"[BW-WORKER] [SHOT] status={http_status} full_h={doc_h_raw}px captured_h={captured_h}px truncated={truncated} shot_kb={len(img_bytes)/1024:.1f}KB q={eff_quality} session_tx={_SESSION_TX_BYTES/1048576:.2f}MB ram={ram_now}MB/512MB title={title[:50]!r}")

                await context.close()
                context = None
                gc.collect()
                _post_ram = _get_container_ram_mb()
                if doc_h_raw > 14000 or _post_ram >= _RAM_RECYCLE_MB:
                    _reason = f"tall page ({doc_h_raw}px)" if _post_ram < _RAM_RECYCLE_MB else f"RAM {_post_ram}MB >= {_RAM_RECYCLE_MB}MB"
                    _log(f"[RAM-GUARD] {_reason} (RAM {_post_ram}MB/512MB) — recycling Chromium proactively to prevent 512MB OOM")
                    await _close_warm_browser()
                    gc.collect()
                return (img_bytes, title, text, http_status, final_url, doc_h_raw, captured_h, truncated, pw_cookies, cookies_expired_skipped, trace)

            try:
                img_bytes, title, text, http_status, final_url, doc_h_raw, captured_h, truncated, pw_cookies, cookies_expired_skipped, trace = await asyncio.wait_for(
                    _execute_capture_inner(),
                    timeout=_CAPTURE_WATCHDOG_SEC,
                )
            except asyncio.TimeoutError:
                _STATS["captures_err"] += 1
                logger.error("[CAPTURE-TIMEOUT] url=%s exceeded %.0fs watchdog — recycling Chromium", url, _CAPTURE_WATCHDOG_SEC)
                if context is not None:
                    try:
                        await context.close()
                    except Exception:
                        pass
                await _close_warm_browser()
                try:
                    asyncio.create_task(_push_worker_logs_to_trackly())
                except Exception:
                    pass
                raise HTTPException(status_code=504, detail=f"Capture exceeded {_CAPTURE_WATCHDOG_SEC:.0f}s watchdog")
            except HTTPException:
                raise
            except Exception as exc:
                _STATS["captures_err"] += 1
                logger.error("[CAPTURE-ERROR] url=%s err=%s\n%s", url, exc, traceback.format_exc())
                if context is not None:
                    try:
                        await context.close()
                    except Exception:
                        pass
                await _close_warm_browser()
                try:
                    asyncio.create_task(_push_worker_logs_to_trackly())
                except Exception:
                    pass
                raise HTTPException(status_code=502, detail=f"Capture failed: {exc}")
    finally:
        _PENDING_QUEUE = max(0, _PENDING_QUEUE - 1)

    # Upload outside _BROWSER_LOCK so next capture can start immediately!
    shot_hash = hashlib.sha256(img_bytes).hexdigest()
    prev_hash = str(payload.get("prev_hash") or "").strip().lower()
    prev_shot_url = str(payload.get("prev_screenshot_url") or "").strip()
    unchanged_shot = False
    upload_err = ""
    upload_status = "ok"
    presigned_put_url = str(payload.get("hf_presigned_put_url") or "").strip()
    presigned_get_url = str(payload.get("hf_presigned_get_url") or "").strip()
    screenshot_url = ""
    if prev_hash and prev_shot_url and prev_hash == shot_hash:
        screenshot_url = prev_shot_url
        unchanged_shot = True
        upload_status = "dedup_reused"
        _log(f"[HASH-DEDUP] Unchanged shot ({shot_hash[:12]}) — skipped HF S3 upload (0KB tx)")
    elif hf_ep and hf_kid and hf_sec:
        screenshot_url, upload_err = await _upload_to_hf_s3(img_bytes, hf_ep, hf_kid, hf_sec, hf_bkt)
        if screenshot_url:
            upload_status = "hf_uploaded"
            _log(f"[HF-UPLOAD] tx={len(img_bytes)/1024:.1f}KB bucket={hf_bkt} url={screenshot_url[:80]}")
        elif presigned_put_url and presigned_get_url:
            screenshot_url, upload_err = await _upload_via_presigned_put(img_bytes, presigned_put_url, presigned_get_url)
            upload_status = "hf_presigned_uploaded" if screenshot_url else (upload_err or "hf_upload_failed")
        else:
            upload_status = upload_err or "hf_upload_failed"
            _log(f"[HF-UPLOAD-FAIL] reason={upload_status} bytes={len(img_bytes)} bucket={hf_bkt}")
    elif presigned_put_url and presigned_get_url:
        screenshot_url, upload_err = await _upload_via_presigned_put(img_bytes, presigned_put_url, presigned_get_url)
        if screenshot_url:
            upload_status = "hf_presigned_uploaded"
            _log(f"[HF-UPLOAD] presigned PUT tx={len(img_bytes)/1024:.1f}KB bucket={hf_bkt} url={screenshot_url[:80]}")
        else:
            upload_status = upload_err or "hf_presigned_failed"
            _log(f"[HF-UPLOAD-FAIL] presigned reason={upload_status} bytes={len(img_bytes)} bucket={hf_bkt}")
    else:
        upload_status = "hf_not_configured"
        upload_err = "hf_not_configured"
        _log(f"[HF-UPLOAD-SKIP] Worker has no HF env vars and no presigned PUT URL — using compressed base64 handoff to Trackly Core")
    dur_ms = int((time.time() - t0) * 1000)
    _log(f"[UPLOAD] status={upload_status} hf_s3_url={screenshot_url or 'none'} unchanged={unchanged_shot} total_ms={dur_ms}")
    _STATS["captures_ok"] += 1
    _STATS["total_active_ms"] += dur_ms
    fallback_b64 = ""
    if (return_base64 or not screenshot_url) and img_bytes:
        try:
            _fb_bytes = await asyncio.to_thread(_downscale_jpeg_sync, img_bytes, 380_000)
            if _fb_bytes:
                fallback_b64 = base64.b64encode(_fb_bytes).decode("ascii")
                _log(f"[HF-FALLBACK-B64] Returning compressed {len(_fb_bytes)/1024:.1f}KB JPEG (orig {len(img_bytes)/1024:.1f}KB) to Trackly Core")
        except Exception as _fb_e:
            _log(f"[HF-FALLBACK-ERR] {type(_fb_e).__name__}: {_fb_e}")
    out: Dict[str, Any] = {
        "ok": True,
        "worker": WORKER_NAME,
        "url": final_url,
        "title": title[:160],
        "http_status": http_status,
        "screenshot_url": screenshot_url,
        "preview_url": screenshot_url,
        "image_base64": fallback_b64,
        "upload_status": upload_status,
        "upload_error": upload_err,
        "shot_hash": shot_hash,
        "unchanged_shot": unchanged_shot,
        "full_page": full_page,
        "full_height_px": doc_h_raw,
        "captured_height_px": captured_h,
        "truncated": truncated,
        "image_bytes_size": len(img_bytes),
        "text": (text or "")[:60000],
        "latency_ms": dur_ms,
        "total_active_minutes": round(_STATS["total_active_ms"] / 60000.0, 2),
        "cookies_injected": len(pw_cookies),
        "cookies_expired_skipped": cookies_expired_skipped,
        "trace": trace,
    }
    try:
        asyncio.create_task(_push_worker_logs_to_trackly())
    except Exception:
        pass
    return out


@app.get("/api/admin/discord-webhook/status")
async def api_admin_discord_webhook_status(request: Request):
    _verify_trackly_caller(request)
    return {"ok": True, **_get_discord_status_dict()}


@app.post("/api/admin/discord-webhook")
async def api_admin_discord_webhook(request: Request):
    global _DISCORD_SYNC_TASK
    _verify_trackly_caller(request)
    try:
        body = await request.json()
    except Exception:
        body = {}
    new_u = str(body.get("webhook_url") or body.get("url") or "").strip()
    if new_u and not _is_valid_discord_webhook(new_u):
        raise HTTPException(status_code=400, detail="Only official https://discord.com/api/webhooks/... URLs are allowed")
    enabled = bool(body.get("enabled", False) and new_u)
    push_now = bool(body.get("push_now", False))
    _apply_discord_webhook_config(new_u, enabled, wake=not push_now)
    # Ensure background loop is alive
    if _DISCORD_SYNC_TASK is None or _DISCORD_SYNC_TASK.done():
        _DISCORD_SYNC_TASK = asyncio.create_task(_discord_worker_logs_loop())
    logger.info("[ADMIN-CMD] Discord logs webhook updated | enabled=%s configured=%s push_now=%s", _DISCORD_LOGS_ENABLED, bool(new_u), push_now)
    stagger_s = max(0.0, min(60.0, float(body.get("stagger_seconds") or 0.0)))
    if push_now and _DISCORD_LOGS_ENABLED:
        if stagger_s > 0.0:
            async def _delayed_push(delay_sec: float):
                await asyncio.sleep(delay_sec)
                await _push_worker_logs_once(_get_http_client(), force=True)
            asyncio.create_task(_delayed_push(stagger_s))
            if _DISCORD_LAST_STATUS == "idle":
                globals()["_DISCORD_LAST_STATUS"] = "queued"
        else:
            await _push_worker_logs_once(_get_http_client(), force=True)
    return {"ok": True, **_get_discord_status_dict()}


@app.post("/api/admin/logs-toggle")
async def api_admin_logs_toggle(request: Request):
    global WORKER_LOGS_ENABLED
    _verify_trackly_caller(request)
    # Render Workers manage their own /logs independently — never disable from Trackly
    WORKER_LOGS_ENABLED = True
    logger.info("[ADMIN-CMD] Ignored external toggle — worker /logs remain independently ON")
    return {"ok": True, "worker": WORKER_NAME, "logs_enabled": True, "independent": True}


# =============================================================================
# UNIFIED /logs PUSH (Replaces Discord spam; pushes batched logs to Trackly)
# =============================================================================
_WORKER_LOG_QUEUE: deque = deque(maxlen=500)
_base_t_raw = (os.getenv("TRACKLY_URL") or os.getenv("TRACKLY_PUBLIC_URL") or os.getenv("TRACKLY_BASE_URL") or "").split(",")[0].strip().rstrip("/")
if _base_t_raw and not _base_t_raw.startswith(("http://", "https://")):
    _base_t_raw = f"https://{_base_t_raw}"
_TRACKLY_LOGS_URL = (os.getenv("TRACKLY_LOGS_URL") or (f"{_base_t_raw}/api/internal/worker-logs" if _base_t_raw else "")).strip()

class _TracklyLogsForwarder(logging.Handler):
    def emit(self, record: logging.LogRecord) -> None:
        try:
            if not globals().get("WORKER_LOGS_ENABLED", True):
                return
            wname = os.getenv("RENDER_SERVICE_NAME") or os.getenv("WORKER_NAME") or "Render-Worker"
            msg = _mask_worker_secrets(self.format(record)[:3000])
            _WORKER_LOG_QUEUE.append({
                "timestamp": datetime.now(IST_OFFSET).strftime("%Y-%m-%d %H:%M:%S"),
                "ts_epoch": round(record.created, 3),
                "level": record.levelname.upper(),
                "source": wname,
                "logger": record.name,
                "message": msg,
            })
        except Exception:
            pass

async def _push_worker_logs_to_trackly() -> bool:
    if not globals().get("WORKER_LOGS_ENABLED", True):
        _WORKER_LOG_QUEUE.clear()
        return True
    if not _WORKER_LOG_QUEUE or not _TRACKLY_LOGS_URL:
        return True
    batch = []
    while _WORKER_LOG_QUEUE and len(batch) < 100:
        batch.append(_WORKER_LOG_QUEUE.popleft())
    if not batch:
        return True
    wname = os.getenv("RENDER_SERVICE_NAME") or os.getenv("WORKER_NAME") or "Render-Worker"
    hdrs = {"Content-Type": "application/json"}
    tok = _get_active_worker_token()
    if tok:
        hdrs["Authorization"] = f"Bearer {tok}"
    if _base_t_raw:
        hdrs["X-Trackly-Origin"] = _base_t_raw
    _self_origin = (os.getenv("RENDER_EXTERNAL_URL") or "").strip()
    if not _self_origin:
        _self_host = (os.getenv("RENDER_EXTERNAL_HOSTNAME") or "").strip()
        if _self_host:
            _self_origin = f"https://{_self_host}"
    if _self_origin:
        hdrs["X-Worker-Origin"] = _self_origin
    try:
        cli = _get_http_client()
        r = await cli.post(_TRACKLY_LOGS_URL, json={"worker": wname, "worker_url": _self_origin, "logs": batch}, headers=hdrs, timeout=10.0)
        if r.status_code == 200:
            try:
                rj = r.json()
                # Keep worker's own /logs 100% independent & always ON regardless of Trackly toggle
                pass
            except Exception:
                pass
            return True
        if r.status_code in (401, 403, 503):
            return False
    except Exception:
        pass
    for item in reversed(batch[-20:]):
        _WORKER_LOG_QUEUE.appendleft(item)
    return False

async def _worker_logs_forwarder_loop():
    backoff = 6.0
    while True:
        try:
            await asyncio.sleep(backoff)
            ok = await _push_worker_logs_to_trackly()
            backoff = 6.0 if ok else min(90.0, backoff * 1.8)
        except asyncio.CancelledError:
            try:
                if _WORKER_LOG_QUEUE and globals().get("WORKER_LOGS_ENABLED", True):
                    await _push_worker_logs_to_trackly()
            except Exception:
                pass
            break
        except Exception:
            backoff = min(120.0, backoff * 1.8)

try:
    _tlf = _TracklyLogsForwarder(level=logging.INFO)
    _tlf.setFormatter(logging.Formatter("%(message)s"))
    logging.getLogger().addHandler(_tlf)
except Exception:
    pass
