#!/usr/bin/env python3
"""Build a public, read-only catalog of Alterna pages from sitemaps and links.

No API keys, logins, form submissions, or private routes. Python 3.10+ stdlib.
Run from any directory: python SUI-0.4/crawl.py --limit 2500
"""
import argparse, concurrent.futures, datetime, gzip, html, io, json, re, threading, time
from collections import Counter, deque
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urljoin, urlsplit, urlunsplit, unquote
from urllib.request import Request, build_opener, HTTPRedirectHandler
from urllib.error import HTTPError, URLError
from urllib.robotparser import RobotFileParser
from xml.etree import ElementTree as ET

BASE = Path(__file__).resolve().parent
DOMAIN = "alterna-edu.ru"
HOSTS = ["alterna-edu.ru", "informatics.alterna-edu.ru", "physics.alterna-edu.ru",
         "ai.alterna-edu.ru", "literature.alterna-edu.ru", "almanacher.alterna-edu.ru",
         "quiz.alterna-edu.ru", "spa.alterna-edu.ru"]
UA = "SUI-Alterna-Catalog/0.4 (public educational page index)"
DENIED = re.compile(r"(?:^|/)(?:admin|api|auth|accounts?|login|logout|register|signup|password|reset-password|profile|cabinet|dashboard|settings|session|invite|join|oauth|private|staff|user|users)(?:/|$)", re.I)
ASSET = re.compile(r"\.(?:js|css|map|json|xml|png|jpe?g|gif|webp|svg|ico|mp[34]|webm|wav|woff2?|ttf|zip|gz|pdf|docx?|xlsx?|pptx?|exe|apk|bin|glb|gltf)$", re.I)
MAX_HTML = 8 * 1024 * 1024
MAX_SITEMAP = 12 * 1024 * 1024
lock = threading.Lock()
robots_lock = threading.Lock()
host_next = {}
robots = {}
problems = Counter()

def allowed_host(host):
    return bool(host and (host == DOMAIN or host.endswith("." + DOMAIN)))

def normalize(url, base=None, *, sitemap=False):
    try:
        p = urlsplit(urljoin(base, url) if base else url)
        if p.scheme not in ("http", "https") or not allowed_host(p.hostname) or p.username or p.password:
            return None
        if p.port not in (None, 80, 443):
            return None
        path = p.path or "/"
        decoded = unquote(path)
        if not sitemap and (DENIED.search(decoded) or ASSET.search(decoded) or decoded.lower().startswith(("/static/", "/media/", "/assets/", "/uploads/"))):
            return None
        return urlunsplit(("https", p.hostname.lower(), path, "", ""))
    except (ValueError, TypeError):
        return None

class RestrictedRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        dest = normalize(newurl, req.full_url, sitemap=True)
        if not dest:
            raise HTTPError(req.full_url, 403, "Redirect outside Alterna", headers, fp)
        return super().redirect_request(req, fp, code, msg, headers, dest)

opener = build_opener(RestrictedRedirect())
def throttle(host, delay=.55):
    with lock:
        now = time.monotonic()
        when = max(now, host_next.get(host, 0))
        host_next[host] = when + delay
    if when > now:
        time.sleep(when - now)

def request(url, max_bytes=MAX_HTML, delay=.55):
    throttle(urlsplit(url).hostname, delay)
    req = Request(url, headers={"User-Agent": UA, "Accept": "text/html,application/xml,text/xml,text/plain,*/*;q=0.1"})
    with opener.open(req, timeout=12) as res:
        final = normalize(res.geturl(), sitemap=True)
        if not final:
            raise ValueError("outside scope")
        body = res.read(max_bytes + 1)
        if len(body) > max_bytes:
            raise ValueError("response too large")
        return final, res.headers, body

def robot(host):
    with robots_lock:
        if host in robots:
            return robots[host]
        rp = RobotFileParser()
        url = "https://" + host + "/robots.txt"
        rp.set_url(url)
        sitemaps = []
        try:
            _, _, body = request(url, 512000)
            lines = body.decode("utf-8", "replace").splitlines()
            rp.parse(lines)
            sitemaps = rp.site_maps() or []
        except HTTPError as ex:
            if ex.code in (401, 403):
                rp.disallow_all = True
            elif ex.code in (404, 410):
                rp.allow_all = True
            else:
                rp.disallow_all = True
                problems["robots_" + str(ex.code)] += 1
        except Exception:
            # Be conservative on a temporarily unreachable robots.txt.
            rp.disallow_all = True
            problems["robots_unreachable"] += 1
        delay = max(.55, float(rp.crawl_delay(UA) or rp.crawl_delay("*") or 0))
        robots[host] = (rp, sitemaps, delay)
        return robots[host]

def sitemap_urls(host):
    rp, maps, delay = robot(host)
    if rp.disallow_all:
        return [], 0
    queue = deque(maps + ["https://" + host + "/sitemap.xml"])
    visited, found = set(), []
    while queue and len(visited) < 70:
        url = normalize(queue.popleft(), sitemap=True)
        if not url or url in visited:
            continue
        visited.add(url)
        try:
            _, _, body = request(url, MAX_SITEMAP, delay)
            if body[:2] == b"\x1f\x8b":
                with gzip.GzipFile(fileobj=io.BytesIO(body)) as z:
                    body = z.read(MAX_SITEMAP + 1)
                if len(body) > MAX_SITEMAP:
                    raise ValueError("sitemap too large")
            root = ET.fromstring(body)
            tag = root.tag.split("}")[-1]
            if tag not in ("sitemapindex", "urlset"):
                continue
            for el in root.findall(".//{*}loc"):
                if not el.text:
                    continue
                if tag == "sitemapindex":
                    queue.append(el.text.strip())
                else:
                    page = normalize(el.text.strip())
                    if page:
                        found.append(page)
        except Exception as ex:
            problems["sitemap_unavailable"] += 1
    return list(dict.fromkeys(found)), len(visited)

class PageParser(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.title, self.heading, self.description = [], [], ""
        self.links, self.canonical = [], None
        self.in_title = self.in_h1 = False
        self.skip = 0

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in ("script", "style", "noscript"):
            self.skip += 1
        if tag == "title":
            self.in_title = True
        if tag == "h1" and not self.heading:
            self.in_h1 = True
        if tag == "a" and a.get("href"):
            self.links.append(a["href"])
        if tag == "link" and "canonical" in (a.get("rel") or "").lower().split():
            self.canonical = a.get("href")
        if tag == "meta" and (a.get("name") or "").lower() == "description":
            self.description = a.get("content") or ""

    def handle_endtag(self, tag):
        if tag in ("script", "style", "noscript"):
            self.skip = max(0, self.skip - 1)
        if tag == "title":
            self.in_title = False
        if tag == "h1":
            self.in_h1 = False

    def handle_data(self, text):
        if self.skip:
            return
        if self.in_title:
            self.title.append(text)
        if self.in_h1:
            self.heading.append(text)

def tidy(s, maxlen=220):
    return re.sub(r"\s+", " ", html.unescape(s)).strip()[:maxlen]

def subject_and_section(url):
    p = urlsplit(url)
    parts = [unquote(x) for x in p.path.split("/") if x]
    host = p.hostname.split(".")[0]
    sub = {"informatics":"inf", "physics":"phy", "ai":"ai", "literature":"lit", "almanacher":"mg"}.get(host)
    by_path = {"informatics":"inf", "physics":"phy", "ai":"ai", "literature":"lit", "almanacher":"mg", "management":"mg"}
    if parts and parts[0].lower() in by_path:
        sub = by_path[parts.pop(0).lower()]
    if sub is None and p.hostname == DOMAIN and parts:
        known_inf = {"history","pc","os","web","ip","net","parallel","dev","info","alphabet","code_decode","info_volumes","ascii","notation","logic","circuits","graphs","boolean","games","image","audiovideo","peripheral","models","dag","trees","fano","entropy","dnf_cnf","advancedboolean","memorynums","coding","executors","blockcoding","documents","officevisual","spreadsheets","spreadsheetanalysis","dataanalysis","databases","alternaoffice"}
        if parts[0].lower() in known_inf:
            sub = "inf"
    return sub or "tool", parts[0] if parts else ""

def crawl_one(url):
    host = urlsplit(url).hostname
    rp, _, delay = robot(host)
    if not rp.can_fetch(UA, url):
        return url, None, "robots"
    try:
        final, headers, body = request(url, delay=delay)
        final = normalize(final)
        if not final or "html" not in headers.get("Content-Type", "").lower():
            return url, None, "non_html_or_private"
        if not robot(urlsplit(final).hostname)[0].can_fetch(UA, final):
            return url, None, "redirect_robots"
        charset = headers.get_content_charset() or "utf-8"
        try:
            text = body.decode(charset, "replace")
        except LookupError:
            text = body.decode("utf-8", "replace")
        page = PageParser()
        page.feed(text)
        canonical = normalize(page.canonical, final) if page.canonical else None
        # A canonical URL is metadata, not proof of a successful fetch.
        subject, section = subject_and_section(final)
        title = tidy(" ".join(page.heading)) or tidy(" ".join(page.title))
        if not title:
            title = unquote(urlsplit(final).path.rstrip("/").split("/")[-1]) or urlsplit(final).hostname
        title = re.sub(r"\s*[·|—]\s*Alterna(?:\s.*)?$", "", title, flags=re.I)
        links = sorted(set(u for h in page.links if (u := normalize(h, final))))
        return url, {"url":final, "title":title, "description":tidy(page.description),
                     "subject":subject, "section":section, "kind":"page", "source":final,
                     "links":links, "canonical":canonical}, None
    except HTTPError as ex:
        return url, None, "http_" + str(ex.code)
    except (URLError, TimeoutError, ValueError, OSError) as ex:
        return url, None, type(ex).__name__
    except Exception as ex:
        return url, None, type(ex).__name__

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=2500, help="Maximum number of attempted HTML URLs")
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    limit = min(10000, max(1, args.limit))
    workers = min(6, max(1, args.workers))
    seed = json.loads((BASE / "catalog.seed.json").read_text(encoding="utf-8"))
    queue, seen, pages, aliases = deque(), set(), {}, {}
    sitemap_count, sitemap_candidates = 0, 0
    def enqueue(url):
        u = normalize(url)
        if u and u not in seen:
            seen.add(u)
            queue.append(u)
    # Start with root and published maps, then all sitemap entries and known links.
    for h in HOSTS:
        enqueue("https://" + h + "/")
    for p in ("/done.html", "/done/", "/knowledge-map/", "/about/"):
        enqueue("https://" + DOMAIN + p)
    for h in HOSTS:
        links, count = sitemap_urls(h)
        sitemap_count += count
        sitemap_candidates += len(links)
        for u in links:
            enqueue(u)
    for row in seed["rows"]:
        if row.get("url"):
            enqueue(row["url"])
    attempted = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        while queue and attempted < limit:
            batch = [queue.popleft() for _ in range(min(workers, len(queue), limit-attempted))]
            attempted += len(batch)
            for original, row, err in pool.map(crawl_one, batch):
                if err:
                    problems[err] += 1
                    continue
                final = row["url"]
                if original != final:
                    aliases[original] = final
                seen.add(final)
                pages[final] = row
                for u in row["links"]:
                    enqueue(u)
                if row.get("canonical"):
                    enqueue(row["canonical"])
            if attempted % 100 < workers:
                print(f"attempted={attempted} pages={len(pages)} queued={len(queue)}", flush=True)
    # Canonicalize only URLs whose destination was actually fetched successfully.
    for url, row in list(pages.items()):
        c = row.get("canonical")
        if c and c != url and c in pages and pages[c].get("canonical") in (None, c):
            aliases[url] = c
            pages.pop(url)
    if not pages:
        raise SystemExit("No public HTML pages fetched. Seed and previous catalog left untouched.")
    for row in pages.values():
        row["links"] = sorted(set(aliases.get(u,u) for u in row["links"] if aliases.get(u,u) != row["url"]))
    out = {"version":1,"mode":"crawl","date":datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
           "note":f"Обход публичных HTML: {len(pages)} адресов, {attempted} попыток, {len(seen)} найденных кандидатов, {len(queue)} в очереди. Закрытые маршруты, ресурсы, недоступные адреса и ограничения robots исключены; полнота не гарантируется.",
           "stats":{"attempted":attempted,"discovered":len(seen),"verified":len(pages),"remaining":len(queue),"sitemaps_attempted":sitemap_count,"sitemap_urls":sitemap_candidates,"errors":dict(problems)},
           "aliases":aliases,"rows":sorted(pages.values(),key=lambda x:(x["subject"],x["section"],x["title"],x["url"]))}
    target=BASE/"catalog.generated.json"
    temp=target.with_suffix(".tmp")
    temp.write_text(json.dumps(out,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    temp.replace(target)
    print(json.dumps(out["stats"],ensure_ascii=False,indent=2),flush=True)

if __name__=="__main__":
    main()
