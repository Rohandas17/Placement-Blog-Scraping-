#!/usr/bin/env python3
"""
Find which other companies shortlisted (for INTERVIEWS only) the same candidates
who were interview-shortlisted for Fujitsu Research of India, Job Code 3.

Shortlists are read from:
  * tables written directly in the blog post, AND
  * files linked from the post: Google Sheets / Docs / Slides, Google Drive files,
    and direct links to .xlsx / .csv / .docx / .pdf files.

Also reads bighome.iitb.ac.in share links (Nextcloud file/folder shares) - files are
downloaded directly, folders are downloaded as a zip (or listed through WebDAV if zip
download is switched off) and every spreadsheet / doc / PDF inside is parsed.

Setup:
    pip install requests beautifulsoup4 openpyxl pypdf xlrd

Usage:
    python placement_scraper.py --cookie-file cookie.txt
    python placement_scraper.py --cookie-file cookie.txt --google-cookie-file gcookie.txt
    python placement_scraper.py --cookie-file cookie.txt --test-link "https://bighome.iitb.ac.in/index.php/s/XXXX"
    python placement_scraper.py --cookie-file cookie.txt --skip-files   # blog tables only

The cookie file may contain (a) the raw "Cookie:" header value, (b) a Netscape
cookies.txt export, or (c) a JSON export from a cookie-manager extension.

Outputs (in the current folder):
    details.csv      - one row per (candidate, company, job code) interview shortlist
    summary.csv      - one row per (company, job code) with the overlapping candidates
    link_report.csv  - every link found in every post and what happened to it
                       (read OK / needs login / folder / unsupported ...). Check this!
"""
import argparse
import csv
import hashlib
import io
import json
import posixpath
import re
import sys
import time
import xml.etree.ElementTree as ET
import zipfile
from collections import Counter, defaultdict
from pathlib import Path
from urllib.parse import parse_qs, unquote, urljoin, urlparse

import requests
from bs4 import BeautifulSoup, Tag

BASE_URL = "https://campus.placements.iitb.ac.in/blog/placement/"
TARGET_COMPANY = "fujitsu research of india"
TARGET_JOB_CODE = "3"

CACHE_DIR = Path(".blog_cache")
FILE_CACHE_DIR = CACHE_DIR / "files"
HEADERS = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                         "(KHTML, like Gecko) Chrome/124.0 Safari/537.36"}
MAX_FILE_BYTES = 60 * 1024 * 1024

JOB_RE = re.compile(r"job\s*code\s*(\d+)\s*[:\-–—]?\s*(.*)", re.I)
# IITB roll numbers: 22B0050, 24M2151, 21D170001, 9-digit older UG rolls
ROLL_RE = re.compile(r"\b(\d{2}[A-Za-z]\d{4,6}|\d{9})\b")
HEADING_TAGS = ["p", "h1", "h2", "h3", "h4", "h5", "h6", "li"]


# ----------------------------------------------------------------------------
# Fetching blog pages
# ----------------------------------------------------------------------------
def fetch(url, session, delay, use_cache=True):
    """GET an HTML page (with on-disk cache). Returns text, or None on 404."""
    CACHE_DIR.mkdir(exist_ok=True)
    cache_file = CACHE_DIR / (hashlib.sha1(url.encode()).hexdigest() + ".html")
    if use_cache and cache_file.exists():
        return cache_file.read_text(encoding="utf-8")
    time.sleep(delay)
    resp = session.get(url, headers=HEADERS, timeout=30)
    if resp.status_code == 404:
        return None
    resp.raise_for_status()
    m = re.search(r"<title>([^<]*)", resp.text[:5000], re.I)
    if m and re.search(r"\bsso\b|sign in|log ?in", m.group(1), re.I):
        print(f"\n  !! Got a LOGIN page instead of the blog for {url}\n"
              f"  !! Your cookie has probably expired - save a fresh one and re-run.", file=sys.stderr)
        return None            # do not cache the login page
    cache_file.write_text(resp.text, encoding="utf-8")
    return resp.text


def find_post_links(soup):
    """Try several strategies to find post permalinks on a listing page."""
    links = []
    for a in soup.select("article .entry-title a, article h1 a, article h2 a, .entry-title a"):
        links.append(a.get("href"))
    if not links:
        for a in soup.select("#main h1 a, #main h2 a, #main h3 a, main h1 a, main h2 a, main h3 a, "
                             ".site-main h1 a, .site-main h2 a, .site-main h3 a"):
            links.append(a.get("href"))
    if not links:
        for a in soup.select("h1 a, h2 a, h3 a"):
            links.append(a.get("href"))
    return [l for l in links if l]


def collect_post_urls(session, delay, max_pages):
    """Walk the paginated blog listing and return every post permalink."""
    urls, seen = [], set()
    page_url, pages = BASE_URL, 0
    while page_url and pages < max_pages:
        html = fetch(page_url, session, delay, use_cache=False)  # never cache listings
        if html is None:
            break
        soup = BeautifulSoup(html, "html.parser")
        found = find_post_links(soup)
        if pages == 0 and not found:
            Path("debug_listing.html").write_text(html, encoding="utf-8")
            t = soup.title.get_text(strip=True) if soup.title else "(no title)"
            if "sso" in t.lower():
                print("\n  !! This is the SSO login page. Pass your logged-in session with\n"
                      "  !! --cookie-file cookie.txt (see instructions).", file=sys.stderr)
            print(f"\n  !! No posts found on the first page.\n"
                  f"  !! Page title: {t!r}, size: {len(html)} chars\n"
                  f"  !! Saved the page as debug_listing.html.\n", file=sys.stderr)
        for href in found:
            if href not in seen:
                seen.add(href)
                urls.append(href)
        nxt = soup.select_one("a.next, link[rel=next]")
        page_url = nxt.get("href") if nxt else None
        pages += 1
        print(f"  listing page {pages}: {len(urls)} posts so far", file=sys.stderr)
    return urls


# ----------------------------------------------------------------------------
# Context detection (which company/job/round does a table or file belong to?)
# ----------------------------------------------------------------------------
def default_kind(title):
    t = title.lower()
    if "interview" in t:
        return "interview"
    if re.search(r"\bgd\b|group discussion", t):
        return "gd"
    if "test" in t or "written" in t or "aptitude" in t:
        return "test"
    return "unknown"


def classify_label(line, kind, status):
    """Strict: update (kind, status) from a short 'Interview Shortlist:' style label."""
    l = line.lower().strip()
    if len(l) > 80:
        return kind, status
    is_short = "shortlist" in l
    is_wait = "waitlist" in l or "wait list" in l
    if not (is_short or is_wait):
        return kind, status
    if "interview" in l:
        kind = "interview"
    elif re.search(r"\bgd\b|group discussion", l):
        kind = "gd"
    elif "test" in l or "written" in l or "aptitude" in l:
        kind = "test"
    status = "waitlist" if is_wait else "shortlist"
    return kind, status


def loose_update(ctx, text):
    """Looser: update ctx (dict) from sheet names, link text, short heading rows."""
    l = text.lower()
    m = JOB_RE.search(text)
    if m:
        ctx["job_code"], ctx["job_title"] = m.group(1), m.group(2).strip()
    if re.search(r"\binterview", l):
        ctx["kind"] = "interview"
    elif re.search(r"\bgd\b|group discussion", l):
        ctx["kind"] = "gd"
    elif re.search(r"\b(test|aptitude|written|coding|assessment)\b", l):
        ctx["kind"] = "test"
    if "waitlist" in l or "wait list" in l:
        ctx["status"] = "waitlist"
    elif "shortlist" in l:
        ctx["status"] = "shortlist"


# ----------------------------------------------------------------------------
# Parsing tables inside the blog post
# ----------------------------------------------------------------------------
def parse_table(table):
    """Return list of (roll, name) from a candidates table."""
    rows = table.find_all("tr")
    if not rows:
        return []
    header = [c.get_text(" ", strip=True).lower() for c in rows[0].find_all(["th", "td"])]
    roll_idx = next((i for i, h in enumerate(header) if "roll" in h), None)
    name_idx = next((i for i, h in enumerate(header) if "name" in h), None)
    has_header = roll_idx is not None or name_idx is not None
    roll_idx = 0 if roll_idx is None else roll_idx
    name_idx = 1 if name_idx is None else name_idx
    out = []
    for tr in rows[1:] if has_header else rows:
        cells = [c.get_text(" ", strip=True) for c in tr.find_all(["td", "th"])]
        if len(cells) <= max(roll_idx, 0):
            continue
        roll = re.sub(r"\s+", "", cells[roll_idx]).upper()
        name = cells[name_idx] if name_idx < len(cells) else ""
        if roll:
            out.append((roll, name))
    return out


def parse_post(html, url):
    soup = BeautifulSoup(html, "html.parser")
    title_el = soup.select_one(".entry-title, h1")
    title = title_el.get_text(" ", strip=True) if title_el else ""
    company = title.split("|")[0].strip()
    time_el = soup.select_one("time.entry-date, time")
    date = (time_el.get("datetime") or time_el.get_text(strip=True)) if time_el else ""

    root = soup.select_one(".entry-content") or soup.select_one("article") or soup
    base_kind = default_kind(title)

    entries = []   # blog-table shortlists
    links = []     # candidate links to files, with the context they appeared in
    job_code, job_title = "", ""
    kind, status = base_kind, "shortlist"

    for el in root.descendants:
        if not isinstance(el, Tag):
            continue
        if el.name == "table":
            if el.find_parent("table"):
                continue
            cands = parse_table(el)
            if cands:
                entries.append(dict(job_code=job_code, job_title=job_title, kind=kind,
                                    status=status, candidates=cands, source="blog table"))
        elif el.name in HEADING_TAGS and not el.find_parent("table"):
            for line in el.get_text("\n").split("\n"):
                line = line.strip()
                if not line:
                    continue
                m = JOB_RE.match(line)
                if m:
                    job_code, job_title = m.group(1), m.group(2).strip()
                    kind, status = base_kind, "shortlist"
                else:
                    kind, status = classify_label(line, kind, status)
        elif el.name in ("a", "iframe"):
            href = el.get("href") or el.get("src")
            if not href or href.startswith(("#", "mailto:", "tel:", "javascript:")):
                continue
            lctx = dict(job_code=job_code, job_title=job_title, kind=kind, status=status)
            text = el.get_text(" ", strip=True)
            tr = el.find_parent("tr")
            for t in ((tr.get_text(" ", strip=True) if tr else ""), text):
                if t and len(t) <= 200:
                    loose_update(lctx, t)
            links.append(dict(url=urljoin(url, href), text=text, **lctx))

    return dict(url=url, title=title, company=company, date=date,
                entries=entries, links=links, base_kind=base_kind)


# ----------------------------------------------------------------------------
# Parsing "grids" (rows of cells) from spreadsheets / docs / PDFs
# ----------------------------------------------------------------------------
def get_roll(cells, roll_idx):
    if roll_idx is not None and roll_idx < len(cells):
        compact = re.sub(r"\s+", "", cells[roll_idx])
        if re.fullmatch(r"(?=.*\d)[A-Za-z0-9]{5,12}", compact):
            return compact.upper()
        # cell holds more than a bare roll (PDF lines like '23B3030 Aaditya Shah'):
        m = ROLL_RE.search(cells[roll_idx])
        if m:
            return m.group(1).upper()
        return None
    for c in cells:
        m = ROLL_RE.search(c)
        if m:
            return m.group(1).upper()
    return None


def guess_name(cells, roll):
    best = ""
    for c in cells:
        if not c or re.sub(r"\s+", "", c).upper() == roll:
            continue
        t = ROLL_RE.sub("", c)
        t = re.sub(r"^\s*\d+[\.\)]?\s+", "", t).strip(" -–|,:;")
        if re.fullmatch(r"[A-Za-z][A-Za-z .'\-]{2,}", t) and len(t) > len(best):
            best = t
    return best


def parse_grid(rows, base):
    """
    Walk rows of cells. Heading-like rows ("Job Code 2 : ...", "Interview Shortlist")
    update the context; header rows (containing 'Roll') tell us which column holds
    roll numbers; other rows with a roll number are candidates.
    Returns a list of entry dicts (same shape as blog-table entries).
    """
    ctx = dict(base)
    roll_idx = name_idx = jc_idx = None
    groups = {}
    for row in rows:
        cells = [re.sub(r"\s+", " ", str(c)).strip() if c is not None else "" for c in row]
        nonempty = [c for c in cells if c]
        if not nonempty:
            continue
        low = [c.lower() for c in cells]

        # header row?
        ridx = next((i for i, c in enumerate(low) if "roll" in c and len(c) <= 30), None)
        if ridx is not None and not ROLL_RE.search(" ".join(cells)):
            roll_idx = ridx if len(nonempty) > 1 else None   # one-cell header (PDF line): no columns
            name_idx = next((i for i, c in enumerate(low)
                             if "name" in c and i != ridx and len(c) <= 30), None)
            jc_idx = next((i for i, c in enumerate(low)
                           if re.search(r"job\s*code|^jc$", c)), None)
            continue

        # candidate row?
        roll = get_roll(cells, roll_idx)
        if roll:
            name = cells[name_idx] if (name_idx is not None and name_idx < len(cells)) else ""
            name = name or guess_name(cells, roll)
            jc = ctx["job_code"]
            if jc_idx is not None and jc_idx < len(cells):
                m = re.search(r"\d+", cells[jc_idx])
                if m:
                    jc = m.group(0)
            key = (jc, ctx["job_title"], ctx["kind"], ctx["status"])
            groups.setdefault(key, []).append((roll, name))
            continue

        # otherwise: a heading / label row
        if len(nonempty) <= 2:
            for t in nonempty:
                if len(t) > 120:
                    continue
                m = JOB_RE.match(t)
                if m:
                    ctx["job_code"], ctx["job_title"] = m.group(1), m.group(2).strip()
                    ctx["kind"], ctx["status"] = base["kind"], "shortlist"
                    roll_idx = name_idx = jc_idx = None
                elif len(t) <= 80:
                    loose_update(ctx, t)

    return [dict(job_code=k[0], job_title=k[1], kind=k[2], status=k[3], candidates=v)
            for k, v in groups.items()]


# ----------------------------------------------------------------------------
# Readers: bytes -> list of (sheet_name, rows)
# ----------------------------------------------------------------------------
class MissingDependency(Exception):
    pass


def read_xlsx(data):
    try:
        import openpyxl
    except ImportError:
        raise MissingDependency("pip install openpyxl")
    wb = openpyxl.load_workbook(io.BytesIO(data), data_only=True, read_only=True)
    out = []
    for ws in wb.worksheets:
        try:
            ws.reset_dimensions()      # some exports carry a wrong/missing sheet size
        except Exception:
            pass
        out.append((ws.title, [list(r) for r in ws.iter_rows(values_only=True)]))
    return out


def read_xls(data):
    try:
        import xlrd
    except ImportError:
        raise MissingDependency("pip install xlrd")
    wb = xlrd.open_workbook(file_contents=data)
    return [(sh.name, [sh.row_values(i) for i in range(sh.nrows)]) for sh in wb.sheets()]


def read_csv(data):
    for enc in ("utf-8-sig", "cp1252", "latin-1"):
        try:
            text = data.decode(enc)
            break
        except UnicodeDecodeError:
            continue
    try:
        dialect = csv.Sniffer().sniff(text[:4096], delimiters=",;\t|")
    except csv.Error:
        dialect = csv.excel
    return [("", list(csv.reader(io.StringIO(text), dialect)))]


W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"


def read_docx(data):
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        root = ET.fromstring(z.read("word/document.xml"))
    body = root.find(W + "body")

    def text_of(el):
        return "".join(t.text or "" for t in el.iter(W + "t"))

    rows = []
    for child in body:
        if child.tag == W + "p":
            rows.append([text_of(child)])
        elif child.tag == W + "tbl":
            for tr in child.iter(W + "tr"):
                rows.append([text_of(tc) for tc in tr.findall(W + "tc")])
    return [("", rows)]


def read_pdf(data):
    try:
        import pypdf
    except ImportError:
        raise MissingDependency("pip install pypdf")
    reader = pypdf.PdfReader(io.BytesIO(data))
    lines = []
    for page in reader.pages:
        lines.extend((page.extract_text() or "").splitlines())
    return [("", [[l] for l in lines])]


def sniff(data):
    head = data[:2048]
    if head.startswith(b"%PDF"):
        return "pdf"
    if head.startswith(b"PK"):
        try:
            names = zipfile.ZipFile(io.BytesIO(data)).namelist()
        except zipfile.BadZipFile:
            return "unknown"
        if any(n.startswith("xl/") for n in names):
            return "xlsx"
        if any(n.startswith("word/") for n in names):
            return "docx"
        return "zip"
    if head.startswith(b"\xd0\xcf\x11\xe0"):
        return "ole"      # old .xls / .doc
    if head.startswith((b"\x89PNG", b"\xff\xd8\xff", b"GIF8")):
        return "image"
    low = head.lstrip().lower()
    if low.startswith((b"<!doctype html", b"<html")) or b"<html" in low[:1000]:
        return "html"
    if b"\x00" in head:
        return "unknown"
    return "text"


PARSEABLE_EXT = {".xlsx", ".xlsm", ".xls", ".csv", ".tsv", ".docx", ".pdf", ".txt", ""}


def parse_zip(data, base, depth):
    """A folder download (zip): parse every spreadsheet/doc/pdf inside it."""
    entries, tried, skipped = [], 0, []
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        for info in z.infolist():
            name = info.filename
            leaf = posixpath.basename(name)
            if info.is_dir() or "__MACOSX" in name or leaf.startswith(("~$", ".")):
                continue
            ext = posixpath.splitext(leaf)[1].lower()
            if ext != ".zip" and ext not in PARSEABLE_EXT:
                skipped.append(f"{leaf} (type {ext})")
                continue
            if info.file_size > MAX_FILE_BYTES:
                skipped.append(f"{leaf} (too large)")
                continue
            b = dict(base)
            for part in name.split("/")[:-1] + [posixpath.splitext(leaf)[0]]:
                if part and len(part) <= 200:
                    loose_update(b, part)      # folder / file names often say 'Interview', 'Job Code 2'
            tried += 1
            try:
                es, note = parse_file_bytes(z.read(info), b, depth + 1)
            except MissingDependency:
                raise
            except Exception as e:
                skipped.append(f"{leaf} ({e.__class__.__name__})")
                continue
            if note:
                skipped.append(f"{leaf} ({note})")
            for e in es:
                e["member"] = name
            entries.extend(es)
    if not entries:
        why = "; ".join(skipped[:4])
        return [], f"folder/zip read ({tried} files tried) but no roll numbers found" + (f" - {why}" if why else "")
    return entries, ""


def parse_file_bytes(data, base, depth=0):
    """bytes + context -> (entries, note). Raises MissingDependency for absent libs."""
    kind = sniff(data)
    if kind == "zip":
        if depth >= 2:
            return [], "archive nested too deeply"
        return parse_zip(data, base, depth)
    if kind == "xlsx":
        grids = read_xlsx(data)
    elif kind == "docx":
        grids = read_docx(data)
    elif kind == "pdf":
        grids = read_pdf(data)
        if not any(r[0].strip() for _, rows in grids for r in rows):
            return [], "PDF has no text (scanned image? OCR not supported)"
    elif kind == "text":
        grids = read_csv(data)
    elif kind == "ole":
        try:
            grids = read_xls(data)
        except MissingDependency:
            raise
        except Exception:
            return [], "old .doc/.ppt (or unreadable .xls) - open it and save as .xlsx/.docx"
    elif kind == "image":
        return [], "image file (OCR not supported)"
    else:
        return [], f"unsupported file type ({kind})"

    entries = []
    for sheet, rows in grids:
        b = dict(base)
        if sheet:
            loose_update(b, sheet)
        entries.extend(parse_grid(rows, b))
    return entries, ""


# ----------------------------------------------------------------------------
# Resolving + downloading linked files
# ----------------------------------------------------------------------------
FOLDER = "FOLDER"


def resolve_link(url):
    """Turn a link into a direct download URL. None = not a file link; FOLDER = Drive folder."""
    u = urlparse(url)
    host, path = u.netloc.lower(), u.path
    if host.endswith("docs.google.com"):
        m = re.search(r"/(spreadsheets|document|presentation)/d/([\w-]+)", path)
        if m:
            kind, fid = m.groups()
            if kind == "spreadsheets":
                return f"https://docs.google.com/spreadsheets/d/{fid}/export?format=xlsx"
            if kind == "document":
                return f"https://docs.google.com/document/d/{fid}/export?format=docx"
            return f"https://docs.google.com/presentation/d/{fid}/export/pdf"
        return None   # forms etc.
    if host.endswith("drive.google.com"):
        if "/folders/" in path:
            return FOLDER
        m = re.search(r"/file/d/([\w-]+)", path)
        fid = m.group(1) if m else (parse_qs(u.query).get("id") or [None])[0]
        if fid:
            return f"https://drive.usercontent.google.com/download?id={fid}&export=download&confirm=t"
        return None
    if host.endswith("sharepoint.com") or host == "1drv.ms":
        if re.search(r"/:[xwbp]:/|\.(xlsx|xlsm|docx|pdf|csv)$", path, re.I) or host == "1drv.ms":
            return url + ("&" if "?" in url else "?") + "download=1"
        return None
    if re.search(r"\.(pdf|xlsx|xlsm|xls|csv|docx)$", path, re.I):
        return url
    return None


def load_cookies(session, raw, domain):
    """Load cookies from text into the session. Accepts a raw 'a=1; b=2' Cookie header
    (scoped to `domain`, so a login cookie is never sent to a different site), a
    Netscape cookies.txt export, or a JSON export. Returns the number of cookies set."""
    raw = raw.strip().lstrip("\ufeff")
    n = 0
    if raw[:1] in "[{":
        try:
            data = json.loads(raw)
            if isinstance(data, dict):
                data = data.get("cookies", [])
            for c in data:
                session.cookies.set(c["name"], c["value"],
                                    domain=c.get("domain") or domain, path=c.get("path") or "/")
                n += 1
            return n
        except (ValueError, KeyError, TypeError):
            pass
    lines = [l for l in raw.splitlines() if l.strip()]
    netscape = [l for l in lines if l.count("\t") >= 6]
    if netscape:
        for l in netscape:
            if l.startswith("#") and not l.startswith("#HttpOnly_"):
                continue
            l = l.replace("#HttpOnly_", "", 1)
            dom, sub, path, _sec, _exp, name, value = (l.split("\t") + [""])[:7]
            if sub.upper() == "TRUE" and not dom.startswith("."):
                dom = "." + dom
            session.cookies.set(name, value.strip(), domain=dom, path=path or "/")
            n += 1
        return n
    raw = re.sub(r"^\s*cookie\s*:\s*", "", raw.replace("\r", "").replace("\n", ""), flags=re.I)
    for part in raw.split(";"):
        if "=" in part:
            k, v = part.strip().split("=", 1)
            session.cookies.set(k, v, domain=domain, path="/")
            n += 1
    return n


def http_get(session, url, retries=3, **kw):
    """session.get with a few retries on network hiccups."""
    kw.setdefault("timeout", 60)
    last = None
    for i in range(retries):
        try:
            return session.get(url, headers=HEADERS, **kw)
        except (requests.ConnectionError, requests.Timeout) as e:
            last = e
            time.sleep(1.5 * (i + 1))
    raise last


def download(url, session, delay, use_cache=True):
    """Download a file. Returns (bytes, None) or (None, error message)."""
    FILE_CACHE_DIR.mkdir(parents=True, exist_ok=True)
    cache = FILE_CACHE_DIR / (hashlib.sha1(url.encode()).hexdigest() + ".bin")
    if use_cache and cache.exists():
        return cache.read_bytes(), None
    time.sleep(delay)
    try:
        resp = http_get(session, url)
    except requests.RequestException as e:
        return None, f"network error ({e.__class__.__name__})"
    final = resp.url
    if "login.microsoftonline.com" in final or "login.live.com" in final:
        return None, "needs Microsoft login - SharePoint link restricted to IITB accounts"
    if "accounts.google.com" in final or "ServiceLogin" in final:
        return None, "needs Google login (use --google-cookie-file)"
    if resp.status_code in (401, 403):
        return None, f"no access (HTTP {resp.status_code}) - file restricted or cookie missing"
    if resp.status_code >= 400:
        return None, f"HTTP {resp.status_code}"
    data = resp.content
    if len(data) > MAX_FILE_BYTES:
        return None, "file too large"
    kind = sniff(data)
    if kind == "html":
        text = data[:300000].decode("utf-8", "ignore")
        low = text.lower()
        m = re.search(r"<title>([^<]*)", low)
        title = m.group(1) if m else ""
        if "accounts.google.com" in low or "servicelogin" in low or "sign in" in title:
            return None, "needs Google login (use --google-cookie-file)"
        if "sso" in title:
            return None, "needs blog login - SSO cookie expired? (refresh --cookie-file)"
        if "you need access" in low or "request access" in low:
            return None, "no access - file is restricted to other accounts"
        return None, "link opened a web page, not a file"
    if kind in ("pdf", "xlsx", "docx", "text", "zip", "ole"):
        cache.write_bytes(data)
    return data, None


# ----------------------------------------------------------------------------
# bighome.iitb.ac.in  (Nextcloud public shares: /index.php/s/<token>)
# ----------------------------------------------------------------------------
BIGHOME_HOST = "bighome.iitb.ac.in"
DAV = "{DAV:}"


def is_bighome(url):
    return urlparse(url).netloc.lower().endswith(BIGHOME_HOST)


def bighome_info(url):
    u = urlparse(url)
    m = re.match(r"^(.*?)/s/([A-Za-z0-9]+)", u.path)
    if not m:
        return None
    q = parse_qs(u.query)          # ignores junk like ?utm_source=...
    return dict(host=u.netloc, prefix=m.group(1), token=m.group(2),
                path=(q.get("path") or [""])[0], file=(q.get("files") or [""])[0])


def _filename_from(resp):
    cd = resp.headers.get("Content-Disposition", "")
    m = re.search(r"filename\*=UTF-8\'\'([^;]+)", cd, re.I) or re.search(r'filename="?([^";]+)', cd, re.I)
    return unquote(m.group(1)) if m else ""


def bighome_webdav_zip(session, info, password, delay):
    """Fallback when /download is disabled: list the share through WebDAV and pack the
    files into an in-memory zip. Returns (zip_bytes, None) or (None, error)."""
    auth = (info["token"], password or "")
    last_err = "WebDAV listing not available"
    for root in ("/public.php/webdav/", f"/public.php/dav/files/{info['token']}/"):
        base = f"https://{info['host']}{root}"
        files, queue, seen = [], [base], set()
        while queue and len(files) < 300:
            url = queue.pop()
            if url in seen:
                continue
            seen.add(url)
            time.sleep(delay)
            try:
                r = session.request("PROPFIND", url, headers={**HEADERS, "Depth": "1"},
                                    auth=auth, timeout=60)
            except requests.RequestException as e:
                last_err = f"WebDAV network error ({e.__class__.__name__})"
                break
            if r.status_code != 207:
                last_err = f"WebDAV HTTP {r.status_code}"
                break
            try:
                tree = ET.fromstring(r.content)
            except ET.ParseError:
                last_err = "WebDAV returned unreadable listing"
                break
            for resp in tree.findall(DAV + "response"):
                href = resp.findtext(DAV + "href") or ""
                full = urljoin(url, href)
                is_dir = resp.find(".//" + DAV + "collection") is not None
                same = unquote(full).rstrip("/") == unquote(url).rstrip("/")
                if same:
                    if not is_dir and url == base:       # single-file share
                        files.append(("shared_file", full))
                    continue
                rel = unquote(full)[len(unquote(base)):].strip("/")
                (queue.append(full) if is_dir else files.append((rel, full)))
        if files:
            buf = io.BytesIO()
            total = 0
            with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
                for rel, full in files:
                    ext = posixpath.splitext(rel)[1].lower()
                    if ext not in PARSEABLE_EXT and ext != ".zip":
                        continue
                    time.sleep(delay)
                    try:
                        fr = http_get(session, full, auth=auth, timeout=120)
                    except requests.RequestException:
                        continue
                    if fr.status_code == 200 and total + len(fr.content) <= MAX_FILE_BYTES * 3:
                        total += len(fr.content)
                        z.writestr(rel, fr.content)
            return buf.getvalue(), None
    return None, last_err


def fetch_bighome(url, session, delay, use_cache, password):
    """Download a bighome share. Returns (bytes, None, filename) or (None, error, '').
    A folder share comes back as zip bytes."""
    info = bighome_info(url)
    if not info:
        return None, "bighome link without a share token", ""
    FILE_CACHE_DIR.mkdir(parents=True, exist_ok=True)
    key = hashlib.sha1(("bighome:" + info["token"] + info["path"] + info["file"]).encode()).hexdigest()
    cache, cache_name = FILE_CACHE_DIR / (key + ".bin"), FILE_CACHE_DIR / (key + ".name")
    if use_cache and cache.exists():
        return cache.read_bytes(), None, (cache_name.read_text(encoding="utf-8") if cache_name.exists() else "")

    time.sleep(delay)
    page = share = None
    prefixes = [info["prefix"]] + [p for p in ("/index.php", "") if p != info["prefix"]]
    for pref in prefixes:                      # some servers only answer on one URL form
        share = f"https://{info['host']}{pref}/s/{info['token']}"
        try:
            page = http_get(session, share)
        except requests.RequestException as e:
            return None, (f"network error ({e.__class__.__name__}) - is bighome reachable from this "
                          f"network? (try campus network / VPN)"), ""
        if page.status_code != 404:
            break
    host_now = urlparse(page.url).netloc.lower()
    title_m = re.search(r"<title>([^<]*)", page.text[:20000], re.I)
    title = title_m.group(1).strip() if title_m else ""
    if page.status_code == 404:
        t = re.search(r"<title>([^<]*)", page.text[:20000], re.I)
        return None, (f"share not found (HTTP 404; token {info['token']!r}; final URL {page.url}; "
                      f"page title {(t.group(1).strip() if t else '-')!r}) - link expired/deleted, "
                      f"or token mistyped - open this link in your browser to confirm"), ""
    if host_now != info["host"].lower() or re.search(r"\bsso\b|sign in|log ?in", title, re.I) \
            and "password" not in page.text.lower()[:200000]:
        return None, "needs login - bighome redirected to a login page (refresh your cookie file)", ""
    if page.status_code in (401, 403):
        return None, f"no access (HTTP {page.status_code})", ""

    # password-protected share?
    soup = BeautifulSoup(page.text, "html.parser")
    pw_input = soup.select_one("input[type=password]")
    if pw_input:
        if not password:
            return None, "share is PASSWORD protected (re-run with --bighome-password)", ""
        form = pw_input.find_parent("form")
        action = urljoin(page.url, form.get("action") or "") if form else share + "/authenticate/showShare"
        fields = {i.get("name"): i.get("value", "") for i in (form.select("input") if form else [])
                  if i.get("name")}
        fields[pw_input.get("name") or "password"] = password
        try:
            time.sleep(delay)
            session.post(action, data=fields, headers=HEADERS, timeout=60)
        except requests.RequestException as e:
            return None, f"network error while sending share password ({e.__class__.__name__})", ""

    params = {}
    if info["path"]:
        params["path"] = info["path"]
    if info["file"]:
        params["files"] = info["file"]
    time.sleep(delay)
    try:
        resp = http_get(session, share + "/download", params=params, timeout=180)
    except requests.RequestException as e:
        return None, f"network error during download ({e.__class__.__name__})", ""

    data, fname = resp.content, _filename_from(resp)
    ok = resp.status_code == 200 and data and sniff(data) != "html"
    if not ok:
        why = f"download HTTP {resp.status_code}" if resp.status_code != 200 else "download returned a web page"
        if pw_input and not password:
            return None, "share is PASSWORD protected (re-run with --bighome-password)", ""
        data, werr = bighome_webdav_zip(session, info, password, delay)
        if not data:
            return None, f"could not download share ({why}; {werr})", ""
        fname = ""
    if len(data) > MAX_FILE_BYTES * 3:
        return None, "share too large", ""
    cache.write_bytes(data)
    cache_name.write_text(fname, encoding="utf-8")
    return data, None, fname


LAST_DOWNLOAD = {}


def preview_bytes(data, nrows=12):
    """Human-readable peek at a downloaded file (used by --test-link)."""
    kind = sniff(data)
    lines = [f"downloaded {len(data)} bytes, detected type: {kind}"]
    try:
        if kind == "zip":
            with zipfile.ZipFile(io.BytesIO(data)) as z:
                names = [i.filename for i in z.infolist() if not i.is_dir()]
            lines.append(f"zip with {len(names)} files:")
            lines += [f"   {n}" for n in names[:30]]
            return "\n".join(lines)
        grids = {"xlsx": read_xlsx, "docx": read_docx, "pdf": read_pdf,
                 "text": read_csv, "ole": read_xls}.get(kind)
        if grids is None:
            return "\n".join(lines)
        for sheet, rows in grids(data):
            shown = [r for r in rows if any(str(c or "").strip() for c in r)]
            lines.append(f"--- sheet {sheet!r}: {len(rows)} rows ({len(shown)} non-empty); first {nrows}:")
            for r in shown[:nrows]:
                lines.append("   " + " | ".join(str(c)[:25] for c in r if c not in (None, ""))[:200])
    except Exception as e:
        lines.append(f"(could not preview: {e.__class__.__name__}: {e})")
    return "\n".join(lines)


def read_link(link, session, delay, use_cache, bighome_password=None):
    """Fetch + parse one link. Returns (entries, result_text)."""
    base = dict(job_code=link["job_code"], job_title=link["job_title"],
                kind=link["kind"], status=link["status"])
    host = urlparse(link["url"]).netloc
    if "." not in host:
        return [], "skipped (junk link - not a real web address)"
    if is_bighome(link["url"]):
        data, err, fname = fetch_bighome(link["url"], session, delay, use_cache, bighome_password)
        if err:
            return [], err
        if fname:
            loose_update(base, posixpath.splitext(fname)[0])
    else:
        target = resolve_link(link["url"])
        if target is None:
            return [], "skipped (not a recognised file link)"
        if target == FOLDER:
            return [], "Drive FOLDER - cannot list contents, open it manually"
        data, err = download(target, session, delay, use_cache)
        if err:
            return [], err
    LAST_DOWNLOAD["data"] = data
    try:
        entries, note = parse_file_bytes(data, base)
    except MissingDependency as e:
        return [], f"missing library ({e})"
    except Exception as e:   # corrupt / odd file
        return [], f"could not parse file ({e.__class__.__name__}: {e})"
    if note:
        return [], note
    for e in entries:
        e["source"] = link["url"] + (f" [{e['member']}]" if e.get("member") else "")
    total = sum(len(e["candidates"]) for e in entries)
    if total == 0:
        return [], "file read, but no roll numbers found in it"
    breakdown = Counter()
    for e in entries:
        breakdown[f"{e['kind']}/{e['status']}"] += len(e["candidates"])
    return entries, "OK: " + ", ".join(f"{n} {k}" for k, n in breakdown.items())


# ----------------------------------------------------------------------------
# Main logic
# ----------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-pages", type=int, default=200)
    ap.add_argument("--delay", type=float, default=0.5, help="seconds between requests")
    ap.add_argument("--include-waitlist", action="store_true")
    ap.add_argument("--cookie", help="raw Cookie header for the blog (IITB SSO session)")
    ap.add_argument("--cookie-file", help="text file with the blog Cookie header value")
    ap.add_argument("--google-cookie", help="raw Cookie header for Google (for restricted Drive files)")
    ap.add_argument("--google-cookie-file", help="text file with the Google Cookie header value")
    ap.add_argument("--bighome-cookie-file", help="extra cookie file used only for bighome.iitb.ac.in")
    ap.add_argument("--bighome-password", help="password for password-protected bighome shares")
    ap.add_argument("--test-link", help="read ONE link, print what was found and exit (debugging)")
    ap.add_argument("--include-unclear", action="store_true",
                    help="also count shortlists whose round (interview/test) could not be determined")
    ap.add_argument("--skip-files", action="store_true", help="ignore linked files (tables only)")
    ap.add_argument("--no-cache", action="store_true")
    args = ap.parse_args()

    session = requests.Session()
    cookie = args.cookie
    if args.cookie_file:
        cookie = Path(args.cookie_file).read_text(encoding="utf-8").strip()
    if cookie:
        n = load_cookies(session, cookie, ".iitb.ac.in")
        print(f"Loaded {n} blog cookie(s).", file=sys.stderr)
        if n == 0:
            print("  !! No cookies could be read from the cookie file - check its format.", file=sys.stderr)
    if args.bighome_cookie_file:
        load_cookies(session, Path(args.bighome_cookie_file).read_text(encoding="utf-8"), BIGHOME_HOST)
    gcookie = args.google_cookie
    if args.google_cookie_file:
        gcookie = Path(args.google_cookie_file).read_text(encoding="utf-8").strip()
    if gcookie:
        load_cookies(session, gcookie, ".google.com")

    if args.test_link:
        link = dict(url=args.test_link, text="", job_code="", job_title="", kind="unknown",
                    status="shortlist")
        entries, result = read_link(link, session, args.delay, False, args.bighome_password)
        print("Result:", result)
        data = LAST_DOWNLOAD.get("data")
        if data:
            ext = {"xlsx": "xlsx", "docx": "docx", "pdf": "pdf", "zip": "zip", "ole": "xls"}.get(sniff(data), "txt")
            Path(f"debug_download.{ext}").write_bytes(data)
            print(preview_bytes(data))
            print(f"\n(Saved the raw download as debug_download.{ext} - open it to compare.)")
        for e in entries:
            print(f"  {len(e['candidates']):>4} rows | job {e['job_code']!r} {e['job_title']!r} | "
                  f"{e['kind']}/{e['status']} | {e['source']}")
        return

    print("Collecting post links...", file=sys.stderr)
    urls = collect_post_urls(session, args.delay, args.max_pages)
    print(f"Found {len(urls)} posts. Fetching and parsing...", file=sys.stderr)

    posts, link_rows = [], []
    for i, u in enumerate(urls, 1):
        html = fetch(u, session, args.delay, use_cache=not args.no_cache)
        if not html:
            continue
        post = parse_post(html, u)
        if not args.skip_files:
            seen_links = set()
            for link in post["links"]:
                if link["url"] in seen_links:
                    continue
                seen_links.add(link["url"])
                entries, result = read_link(link, session, args.delay, not args.no_cache,
                                            args.bighome_password)
                post["entries"].extend(entries)
                link_rows.append(dict(
                    post_title=post["title"], post_url=u, link_url=link["url"],
                    link_text=link["text"], result=result,
                    rolls_found=sum(len(e["candidates"]) for e in entries)))
        posts.append(post)
        if i % 10 == 0:
            print(f"  parsed {i}/{len(urls)}", file=sys.stderr)

    # ---- link report -------------------------------------------------------
    if link_rows:
        with open("link_report.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=["post_title", "post_url", "link_url",
                                              "link_text", "result", "rolls_found"])
            w.writeheader()
            w.writerows(link_rows)
        tally = Counter()
        for r in link_rows:
            if r["result"].startswith("OK"):
                tally["read OK"] += 1
            elif r["result"].startswith("skipped"):
                tally["skipped (not a file link)"] += 1
            else:
                tally[r["result"]] += 1
        print("\nLinked files:")
        for k, n in tally.most_common():
            print(f"  {n:>3}  {k}")
        problems = [r for r in link_rows
                    if not r["result"].startswith(("OK", "skipped"))]
        if problems:
            print(f"\n  {len(problems)} linked file(s) could NOT be read - see link_report.csv.\n"
                  "  Shortlists inside them are missing from the results below.")

    ok_status = {"shortlist", "waitlist"} if args.include_waitlist else {"shortlist"}

    def wanted(entry):
        kinds = {"interview", "unknown"} if args.include_unclear else {"interview"}
        return entry["kind"] in kinds and entry["status"] in ok_status

    # 1) Seed: candidates interview-shortlisted at Fujitsu, Job Code 3
    seed = {}
    for p in posts:
        if TARGET_COMPANY not in p["company"].lower():
            continue
        for e in p["entries"]:
            if wanted(e) and e["job_code"] == TARGET_JOB_CODE:
                for roll, name in e["candidates"]:
                    seed[roll] = name

    if not seed:
        print("\nCould not find the Fujitsu Job Code 3 interview shortlist. "
              "Fujitsu entries the parser saw:")
        for p in posts:
            if TARGET_COMPANY in p["company"].lower():
                for e in p["entries"]:
                    print(f"  {p['title']!r} | job {e['job_code']!r} | {e['kind']} | "
                          f"{e['status']} | {len(e['candidates'])} rows | {e['source']}")
        sys.exit(1)

    print(f"\nFujitsu (Job Code {TARGET_JOB_CODE}) interview shortlist: {len(seed)} candidates")

    # 2) Cross-reference every other interview shortlist
    details, summary = [], defaultdict(set)
    for p in posts:
        if TARGET_COMPANY in p["company"].lower():
            continue
        for e in p["entries"]:
            if not wanted(e):
                continue
            for roll, name in e["candidates"]:
                if roll in seed:
                    details.append(dict(roll=roll, name=name or seed[roll],
                                        company=p["company"], job_code=e["job_code"],
                                        job_title=e["job_title"], status=e["status"],
                                        post_date=p["date"], url=p["url"],
                                        source=e["source"]))
                    summary[(p["company"], e["job_code"], e["job_title"])].add(roll)

    # de-duplicate (same student listed twice in a post/file)
    uniq = {}
    for d in details:
        uniq[(d["roll"], d["company"], d["job_code"], d["status"], d["url"])] = d
    details = list(uniq.values())

    with open("details.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=["roll", "name", "company", "job_code", "job_title",
                                          "status", "post_date", "url", "source"])
        w.writeheader()
        w.writerows(sorted(details, key=lambda r: (r["company"], r["roll"])))

    with open("summary.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["company", "job_code", "job_title", "num_common_candidates", "rolls"])
        for (c, jc, jt), rolls in sorted(summary.items(), key=lambda kv: -len(kv[1])):
            w.writerow([c, jc, jt, len(rolls), "; ".join(sorted(rolls))])

    print(f"\n{len(summary)} other interview shortlists include these candidates:\n")
    for (c, jc, jt), rolls in sorted(summary.items(), key=lambda kv: -len(kv[1])):
        label = f"{c} (Job {jc}: {jt})" if jc else c
        print(f"  {len(rolls):>3}  {label}")
    print("\nSaved details.csv, summary.csv" + (" and link_report.csv" if link_rows else ""))


if __name__ == "__main__":
    main()
