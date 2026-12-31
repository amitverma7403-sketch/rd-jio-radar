"""
tracker.py - the engine: checks stock and price, finds where a product is available, sends Telegram alerts.
Run:  python3 tracker.py                      (tracker + bot + dashboard)
      python3 tracker.py test <link> [pin]    (one check, shows every step; sends nothing)
      python3 tracker.py phones 110001,400001 (every 5G smartphone of both shops at up to 10 pincodes, full speed)
      python3 tracker.py export               (every crawled product as catalog files for PriceGrid)
      python3 tracker.py crawltest            (tries the crawler on both shops; sends nothing)
"""
import collections
import csv
import datetime
import gzip
import hashlib
import html
import json
import os
import re
import sqlite3
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))


def _load_env():
    path = os.path.join(HERE, ".env")
    if os.path.exists(path):
        for line in open(path, encoding="utf-8-sig"):          # Notepad can put a hidden mark at the start
            line = line.strip()
            if line and not line.startswith("#") and "=" in line:
                k, v = line.split("=", 1)
                os.environ.setdefault(k.strip(), v.strip().strip('"').strip("'"))


_load_env()
for _s in (sys.stdout, sys.stderr):                           # the Windows console can't print every character of a product name
    if hasattr(_s, "reconfigure"):
        _s.reconfigure(encoding="utf-8", errors="replace")
import requests  # noqa: E402

import shops  # noqa: E402
from shops import LOCATIONS, ShopError, parse_link  # noqa: E402

env = lambda k, d="": os.environ.get(k, d).strip()  # noqa: E731
IST = datetime.timezone(datetime.timedelta(hours=5, minutes=30))
LOG = collections.deque(maxlen=2000)
SHOP = {"rd": "Reliance Digital", "jm": "JioMart", "jq": "JioMart Quick"}          # rd / jm / jq = the three ways a product can be bought

# setting: (default, lowest, highest, label, hint)
SETTINGS = {
    "cycle_s": (20, 5, 3600, "Check every (seconds)", "Pause between two rounds of all active products."),
    "rps_rd": (6, 0.2, 200, "Reliance Digital speed", "Requests per second."),
    "rps_jm": (6, 0.2, 200, "JioMart speed", "Requests per second, JioMart and Quick together."),
    "workers": (12, 1, 200, "Workers", "Checks running at the same time, for each shop."),
    "drop_pct": (1, 0, 90, "Price drop alert from (%)", "Smaller drops are saved but not sent."),
    "repeat_min": (0, 0, 1440, "Repeat stock alert (minutes)", "0 = one alert when it comes in stock. 5 = again every 5 minutes while it stays."),
    "list_min": (20, 3, 1440, "Crawl again every (minutes)", "Each category is read again this long after its last round."),
    "list_drop_pct": (5, 0, 90, "Crawler: price drop from (%)", "Alert for products found by the crawler."),
    "crawlers": (6, 1, 20, "Categories at the same time", "For each shop. More = a round is through sooner; the shop's speed limit above still holds."),
    "list_drop_rs": (0, 0, 100000, "Crawler: price drop from (₹)", "Smaller drops are saved but not sent. Set 300-500 when you crawl every category, or cheap items flood Telegram."),
    "offers_min": (30, 0, 1440, "Check offers every (minutes)", "Bank offers, No Cost EMI, coupons. 0 = off."),
    "offer_rs": (500, 0, 50000, "Offer alert from (₹)", "New or bigger offers below this are saved but not sent."),
    "list_pages": (400, 1, 2000, "Pages per category", "Reliance has 20 products a page, JioMart and collections 12."),
}


def is_5g(title):
    """A 5G smartphone? Most names say 5G; iPhones, Pixels and a few flagships are 5G without saying so."""
    t = str(title or "")
    if not re.search(r"\d\s?(GB|TB)\b", t, re.I) or re.search(r"\b(tab|tablet|i?pad|watch|laptop|router|case|cover|refurbished|renewed|pre-?owned)\b", t, re.I) or re.search(r"\b4G\b", t, re.I):
        return False
    return bool(re.search(r"\b5G\b", t, re.I) or re.search(r"iPhone\s*(1[2-9]|[2-9]\d|Air)|Pixel\s*([6-9]|[1-9]\d)|Galaxy\s*(S2[1-9]|S[3-9]\d|Z\s*(Fold|Flip))|OnePlus\s*(1\d|Open)|Nothing Phone|\b(Moto(rola)?\s+)?Edge\s*\d\d|Reno\s*\d\d|Find [XN]|iQOO|Vivo (X|V)\s?\d{2,3}|realme (GT|P\d)|POCO [XF]\d|Razr", t, re.I))


def pid(url):
    """A short name for a proxy, so its address never has to travel to the page and back."""
    return hashlib.sha256(url.encode()).hexdigest()[:12]


def now_str(t=None):
    return datetime.datetime.fromtimestamp(t or time.time(), IST).strftime("%d %b %I:%M:%S %p")


def log(msg):
    line = f"{now_str()} | {msg}"
    LOG.append(line)
    print(line, flush=True)


def inr(n):
    if n in (None, ""):
        return "-"
    s, neg = f"{abs(float(n)):.2f}".rstrip("0").rstrip("."), float(n) < 0
    whole, _, dec = s.partition(".")
    if len(whole) > 3:
        whole = re.sub(r"(?<=\d)(?=(\d\d)+$)", ",", whole[:-3]) + "," + whole[-3:]
    return ("-" if neg else "") + "₹" + whole + ("." + dec if dec else "")


def place_name(pin):
    r = LOCATIONS.get(str(pin))
    return f"{pin} {r[2]}, {r[1]}" if r and r[2] and r[2] != r[1] else f"{pin} {r[1]}" if r else str(pin)


def read_pins(text):
    """Pincodes in any text; 'delhi' style city names work too. -> (pins, words not understood)"""
    pins, bad = [], []
    for w in re.split(r"[,;\n]+", str(text or "")):
        w = w.strip()
        if not w:
            continue
        found = re.findall(r"(?<!\d)[1-8]\d{5}(?!\d)", w)
        city = [] if found else [p for p, r in LOCATIONS.items() if r[1].lower() == w.lower()]
        if not found and not city:
            bad.append(w)
        pins += [p for p in found + city if p not in pins]
    return list(dict.fromkeys(pins)), bad


# ============================================================ database
class DB:
    def __init__(self, path):
        self.c, self.lock = sqlite3.connect(path, check_same_thread=False), threading.RLock()
        self.c.row_factory = sqlite3.Row
        self.c.executescript("""
        PRAGMA journal_mode=WAL; PRAGMA synchronous=NORMAL;
        CREATE TABLE IF NOT EXISTS products(id TEXT PRIMARY KEY, shop TEXT, slug TEXT, url TEXT, title TEXT, image TEXT, aff TEXT, extra TEXT DEFAULT '{}', ways TEXT, pins TEXT DEFAULT '[]',
            target REAL, active INT DEFAULT 0, created REAL, checked REAL, error TEXT, UNIQUE(shop, slug));
        CREATE TABLE IF NOT EXISTS state(pid TEXT, way TEXT, pin TEXT, available INT, price REAL, mrp REAL, qty INT, delivery TEXT, store TEXT, since REAL, checked REAL, misses INT DEFAULT 0, sent REAL,
            PRIMARY KEY(pid, way, pin));
        CREATE TABLE IF NOT EXISTS best(pid TEXT, way TEXT, base REAL, low REAL, low_at REAL, hit INT DEFAULT 0, PRIMARY KEY(pid, way));
        CREATE TABLE IF NOT EXISTS prices(pid TEXT, way TEXT, at REAL, price REAL);
        CREATE INDEX IF NOT EXISTS ix_prices ON prices(pid, way, at);
        CREATE TABLE IF NOT EXISTS alerts(id INTEGER PRIMARY KEY, at REAL, kind TEXT, pid TEXT, way TEXT, title TEXT, text TEXT, url TEXT, sent INT);
        CREATE TABLE IF NOT EXISTS places(pin TEXT PRIMARY KEY, data TEXT);
        CREATE TABLE IF NOT EXISTS quick(id TEXT, dept TEXT, name TEXT, city TEXT, pin TEXT, lat REAL, lon REAL, open TEXT, close TEXT, seen REAL, PRIMARY KEY(id, dept));
        CREATE TABLE IF NOT EXISTS scans(id INTEGER PRIMARY KEY, pid TEXT, way TEXT, scope TEXT, at REAL, done_at REAL, total INT, done INT DEFAULT 0, errors INT DEFAULT 0, found INT DEFAULT 0, status TEXT);
        CREATE TABLE IF NOT EXISTS hits(scan INT, pin TEXT, city TEXT, available INT, price REAL, qty INT, delivery TEXT, store TEXT, note TEXT, PRIMARY KEY(scan, pin));
        CREATE TABLE IF NOT EXISTS lists(id INTEGER PRIMARY KEY, shop TEXT, url TEXT UNIQUE, name TEXT, active INT DEFAULT 1, checked REAL, items INT DEFAULT 0, error TEXT);
        CREATE TABLE IF NOT EXISTS list_items(list INT, slug TEXT, title TEXT, url TEXT, image TEXT, price REAL, mrp REAL, base REAL, low REAL, prev REAL, changed REAL, seen REAL, PRIMARY KEY(list, slug));
        CREATE TABLE IF NOT EXISTS settings(k TEXT PRIMARY KEY, v TEXT);
        """)
        self.run("UPDATE scans SET status='stopped' WHERE status='running'")
        have = {r["name"] for r in self.all("PRAGMA table_info(lists)")}
        for col in ("done INT DEFAULT 0", "total INT DEFAULT 0", "tried REAL", "track INT DEFAULT 0"):
            if col.split()[0] not in have:
                self.run("ALTER TABLE lists ADD COLUMN " + col)
        for table, col in (("products", "auto INT DEFAULT 0"), ("list_items", "code TEXT"), ("list_items", "ok INT DEFAULT 1"), ("list_items", "cat TEXT"), ("list_items", "brand TEXT"), ("list_items", "bname TEXT"), ("list_items", "c1 TEXT"), ("list_items", "c2 TEXT")):
            if col.split()[0] not in {r["name"] for r in self.all(f"PRAGMA table_info({table})")}:
                self.run(f"ALTER TABLE {table} ADD COLUMN {col}")
        self.run("CREATE TABLE IF NOT EXISTS offers(pid TEXT PRIMARY KEY, at REAL, data TEXT, error TEXT)")
        self.run("CREATE INDEX IF NOT EXISTS ix_items ON list_items(slug)")
        self.run("CREATE INDEX IF NOT EXISTS ix_drops ON list_items(changed) WHERE prev IS NOT NULL")

    def run(self, q, *a):
        with self.lock, self.c:
            return self.c.execute(q, a)

    def all(self, q, *a):
        with self.lock:
            return [dict(r) for r in self.c.execute(q, a).fetchall()]

    def one(self, q, *a):
        with self.lock:
            r = self.c.execute(q, a).fetchone()
        return dict(r) if r else None


# ============================================================ engine
class Engine:
    def __init__(self, db_path=None):
        self.db_path = db_path or os.path.join(HERE, "radar.db")
        self.db = DB(self.db_path)
        self.paused = (self.db.one("SELECT v FROM settings WHERE k='paused'") or {}).get("v") == "1"
        rd = shops.Client("rd", proxy=env("RELIANCE_PROXY") or env("PROXY"), log=log)
        jm = shops.Client("jm", proxy=env("JIOMART_PROXY") or env("PROXY"), log=log)
        self.clients = {"rd": rd, "jm": jm}
        self.px = json.loads((self.db.one("SELECT v FROM settings WHERE k='proxies'") or {"v": "null"})["v"]) or {}
        for k, name in (("rd", "RELIANCE_PROXY"), ("jm", "JIOMART_PROXY")):          # .env is only the starting point; the Proxy page wins once it was used
            if k not in self.px:
                try:
                    url = shops.read_proxy(env(name) or env("PROXY")) if env(name) or env("PROXY") else ""
                except ValueError:
                    url = ""
                    log(f"[proxy] the proxy in .env for {SHOP[k]} is not readable")
                self.px[k] = {"on": bool(url), "list": [url] if url else []}
            self.clients[k].set_proxies(self.px[k]["list"] if self.px[k]["on"] else [])
        places = {r["pin"]: json.loads(r["data"]) for r in self.db.all("SELECT * FROM places")}
        self.rd, self.jm = shops.Reliance(rd), shops.JioMart(jm, places, lambda p: self.db.run("INSERT OR REPLACE INTO places VALUES(?,?)", p["pin"], json.dumps(p)))
        self.stop_scan, self.scan_lock, self.add_lock, self.sync_lock, self.rd_info = set(), threading.Lock(), threading.Lock(), threading.RLock(), {}
        self.gates, self.told, self.wake_lists, self.busy = {}, {}, threading.Event(), {}
        self.tested = {"rd": {}, "jm": {}}
        self.pools, self.phones = {}, json.loads((self.db.one("SELECT v FROM settings WHERE k='phones'") or {"v": "null"})["v"])      # phones: the pincodes of the 5G tracker, or None
        self.crawling = (self.db.one("SELECT v FROM settings WHERE k='crawling'") or {}).get("v") != "0"
        self.started, self.round = time.time(), {}
        self.outbox, self.wake, self._seen_quick = collections.deque(), threading.Event(), set()
        self.apply()

    # ---- settings
    def get(self, k):
        r = self.db.one("SELECT v FROM settings WHERE k=?", k)
        try:
            return float(r["v"]) if r else SETTINGS[k][0]
        except ValueError:
            return SETTINGS[k][0]

    def set(self, k, v):
        _, lo, hi = SETTINGS[k][:3]
        self.db.run("INSERT OR REPLACE INTO settings VALUES(?,?)", k, str(max(lo, min(hi, float(v)))))
        self.apply()

    def apply(self):
        self.clients["rd"].rps, self.clients["jm"].rps = self.get("rps_rd"), self.get("rps_jm")

    def pause(self, on):
        self.paused = bool(on)
        self.db.run("INSERT OR REPLACE INTO settings VALUES('paused',?)", "1" if on else "0")
        log("tracking " + ("paused" if on else "running"))
        self.wake.set()

    # ---- proxies
    def save_proxies(self, shop):
        x = self.px[shop]
        self.db.run("INSERT OR REPLACE INTO settings VALUES('proxies',?)", json.dumps(self.px))
        self.clients[shop].set_proxies(x["list"] if x["on"] else [])
        log(f"[proxy] {SHOP[shop]}: " + (f"on, {len(x['list'])} in the list" if x["on"] else "off"))
        self.wake.set()
        self.wake_lists.set()

    def proxy_add(self, text, who):
        """-> how many were added. Nothing is saved when a line can't be read."""
        urls, bad = [], []
        for n, line in enumerate(str(text or "").splitlines(), 1):
            if line.strip():
                try:
                    urls.append(shops.read_proxy(line))
                except ValueError:
                    bad.append(str(n))
        if bad:
            raise ValueError(f"Line {', '.join(bad[:8])} is not a proxy. Use http://user:password@host:port or host:port:user:password.")
        if not urls:
            raise ValueError("Paste at least one proxy.")
        n = 0
        for shop in who:
            x = self.px[shop]
            new = [u for u in dict.fromkeys(urls) if u not in x["list"]]
            if len(x["list"]) + len(new) > 1000:
                raise ValueError("At most 1,000 proxies per shop.")
            n += len(new)
            x["list"], x["on"] = x["list"] + new, True
            self.save_proxies(shop)
        return n

    def proxy_test(self, shop):
        """Every proxy of a shop (the first 50): its address on the internet, and one normal question to the shop."""
        def one(u):
            out, t0 = {"id": pid(u)}, time.time()
            try:
                r = shops.cffi.get("https://api.ipify.org?format=json", proxies={"http": u, "https": u}, timeout=15)
                out["ip"] = str(r.json().get("ip"))[:45]
            except Exception as e:
                out["error"] = "wrong user name or password" if "407" in str(e) else "no connection (" + type(e).__name__ + ")"
                return out
            c = shops.Client("test", proxy=u, timeout=15)
            t0 = time.time()
            try:
                api = shops.Reliance(c) if shop == "rd" else shops.JioMart(c)
                if shop == "rd":
                    c.call("GET", f"{shops.RD}/api/service/application/logistics/v1.0/pincode/110001", headers=api._auth(), tries=1)
                else:
                    c.call("GET", f"{shops.JM}/api/service/application/logistics/v1.0/pincode/110001", headers=api._head(), sdk="1.10.3-89", tries=1)
                out["ms"] = int((time.time() - t0) * 1000)
            except ShopError as e:
                out["error"] = f"works, but {SHOP[shop]} answers {e}"
            return out
        urls = self.px[shop]["list"][:50]
        if not urls:
            raise ValueError("Add a proxy first.")
        with ThreadPoolExecutor(10) as ex:
            res = list(ex.map(one, urls))
        self.tested[shop] = {r["id"]: r for r in res}
        good = {r["id"] for r in res if not r.get("error")}
        with self.clients[shop].lock:
            for p in self.clients[shop].plist:
                if pid(p["url"]) in good:
                    p["rest"], p["row"] = 0.0, 0
        return len(good), len(res)

    # ---- products
    @staticmethod
    def _p(p):
        if p:
            p["pins"], p["ways"], p["extra"] = json.loads(p["pins"]), p["ways"].split(","), json.loads(p["extra"] or "{}")
        return p

    def product(self, pid):
        return self._p(self.db.one("SELECT * FROM products WHERE id=?", str(pid or "").strip().upper()))

    def products(self, where="1", *a):
        return [self._p(p) for p in self.db.all(f"SELECT * FROM products WHERE {where} ORDER BY created DESC, id DESC", *a)]

    def next_id(self, shop):
        pre = "RD" if shop == "rd" else "JM"
        return f"{pre}{(self.db.one('SELECT MAX(CAST(SUBSTR(id,3) AS INT)) n FROM products WHERE id LIKE ?', pre + '%')['n'] or 0) + 1:03d}"

    # ---- every 5G smartphone of both shops, at up to 10 pincodes
    def phones_on(self, pins):
        """pins = up to 10 pincodes to start (or change) it, None to stop."""
        if pins is not None and not 1 <= len(pins) <= 10:
            raise ValueError(f"Give 1 to 10 pincodes (you gave {len(pins)}).")
        self.phones = pins
        self.db.run("INSERT OR REPLACE INTO settings VALUES('phones',?)", json.dumps(pins))
        if pins is None:
            self.db.run("UPDATE products SET active=0 WHERE auto=1")
            log("[5G] tracking stopped")
            return {}
        self.db.run("UPDATE products SET active=1, pins=? WHERE auto=1", json.dumps(pins))
        self.db.run(f"DELETE FROM state WHERE pid IN (SELECT id FROM products WHERE auto=1) AND pin NOT IN ({','.join('?' * len(pins))})", *pins)
        self.db.run("UPDATE lists SET active=0 WHERE url LIKE '%category=mobiles-tablets' OR url LIKE '%category=mobiles'")      # an older version picked this one: 188,000 cases and chargers
        errors = {}
        for shop in ("rd", "jm"):
            try:
                cats = [c for c in self.categories(shop) if re.search(r"^smart ?phones?$|^mobiles$|^mobiles & tablets$", c["name"], re.I)]
                best = next((c for w in ("smart", "mobiles$", "mobiles &") for c in cats if re.match(w, c["name"], re.I)), None)
                if not best:
                    raise ShopError("no smartphone category in its list")
                if not self.crawl(shop, [best["url"]]):
                    self.db.run("UPDATE lists SET active=1, error=NULL, checked=CASE WHEN checked IS NULL THEN NULL ELSE 1 END WHERE url=?", best["url"])
                    self.sync_phones(shop)
            except ShopError as e:
                errors[SHOP[shop]] = str(e)
                log(f"[5G] {SHOP[shop]}: {e}")
        if not self.crawling:
            self.crawl_on(True)
        self.wake_lists.set()
        self.wake.set()
        return errors

    # JioMart phones are asked once per pincode: that answer already says whether a Quick store or the courier delivers
    def is_phone_list(self, L):
        return bool(self.phones and re.search(r"category=(smart-?phones?|smartphones-l3)$", L["url"]))

    CATEGORY_MAX = 3000                                       # products that join from whole categories; every one is asked at every pincode, so there is a limit

    def sync_phones(self, shop):
        """What the crawler found joins the tracker: 5G phones (auto=1), and every product of a category marked "Track products" (auto=2)."""
        n = collections.Counter()
        with self.sync_lock:
            have, room = {r["slug"]: r["auto"] for r in self.db.all("SELECT slug, auto FROM products WHERE shop=?", shop)}, self.CATEGORY_MAX - self.db.one("SELECT COUNT(*) n FROM products WHERE auto=2")["n"]
            for L in self.db.all("SELECT * FROM lists WHERE shop=?", shop):
                phone = self.is_phone_list(L)
                if not phone and not L["track"]:
                    continue
                for r in self.db.all("SELECT * FROM list_items WHERE list=? ORDER BY ok DESC", L["id"]):
                    kind = 1 if phone and is_5g(r["title"]) else 2 if L["track"] else 0
                    if kind == 1 and have.get(r["slug"]) == 2:             # it came with a category first: now it belongs to the 5G phones
                        self.db.run("UPDATE products SET auto=1, active=1, pins=? WHERE shop=? AND slug=?", json.dumps(self.phones), shop, r["slug"])
                        have[r["slug"]] = 1
                    if not kind or r["slug"] in have or (shop == "rd" and not r["code"]) or (kind == 2 and room <= 0):
                        continue
                    have[r["slug"]] = kind
                    room -= kind == 2
                    with self.add_lock:
                        self.db.run("INSERT OR IGNORE INTO products(id,shop,slug,url,title,image,aff,extra,ways,pins,active,auto,created) VALUES(?,?,?,?,?,?,NULL,?,?,?,1,?,?)", self.next_id(shop), shop, r["slug"], r["url"], r["title"], r["image"],
                                    json.dumps({"article": r["code"], "size": "OS"}), shop, json.dumps(self.phones if kind == 1 else self.category_pins()), kind, time.time())
                    n[kind] += 1
        for kind, what in ((1, "[5G] %s: %d new phones are tracked now"), (2, "[categories] %s: %d new products are tracked now")):
            if n[kind]:
                log(what % (SHOP[shop], n[kind]))
                self.wake.set()
        return sum(n.values())

    def category_pins(self):
        return self.phones or read_pins(env("DEFAULT_PINCODES", "125001"))[0]

    def export(self, folder=None):
        """Every crawled product as PriceGrid catalog files: exports/<shop>-catalog.csv.gz. -> [(file, products)]"""
        folder, out, self.export_note = folder or os.path.join(HERE, "exports"), [], []
        os.makedirs(folder, exist_ok=True)
        c = sqlite3.connect(self.db_path)                     # its own connection: the tracker keeps running meanwhile
        try:
            for shop, name in (("rd", "reliancedigital"), ("jm", "jiomart")):
                path, n, bare = os.path.join(folder, f"{name}-catalog.csv.gz"), 0, 0
                known = {}                                    # brands the shop itself named: they also fit products that were read before brands were saved
                for (b,) in c.execute("SELECT DISTINCT i.bname FROM list_items i JOIN lists l ON l.id=i.list WHERE l.shop=? AND i.bname IS NOT NULL", (shop,)):
                    known.setdefault(b.lower(), b)
                with gzip.open(path + ".part", "wt", encoding="utf-8", newline="") as fh:
                    w = csv.writer(fh)
                    w.writerow(["Product ID", "Platform", "Name", "Brand", "MRP", "Category", "Subcategory", "Updated at", "Image URL", "Deeplink"])
                    for slug, title, brand, mrp, price, c1, c2, seen, img, url in c.execute("SELECT i.slug, i.title, MAX(i.bname), i.mrp, i.price, MAX(COALESCE(i.c1, l.name)), MAX(COALESCE(i.c2, '')), MAX(i.seen), i.image, i.url "
                                                                                           "FROM list_items i JOIN lists l ON l.id=i.list WHERE l.shop=? GROUP BY i.slug", (shop,)):
                        if not brand and known:
                            words = title.lower().split()
                            brand = next((known[k] for k in (" ".join(words[:i]) for i in range(min(4, len(words)), 0, -1)) if k in known), None)
                        bare += not brand
                        w.writerow([slug, name, title, brand or "", int(mrp or price or 0) or "", c1, c2, datetime.datetime.fromtimestamp(seen, IST).strftime("%Y-%m-%d"), img or "", url])
                        n += 1
                if n:
                    os.replace(path + ".part", path)
                    out.append((path, n))
                    if bare > n / 10:
                        self.export_note.append(f"{SHOP[shop]}: {bare:,} of {n:,} products have no brand yet. Let the tracker finish one more round, then export again.")
                else:
                    os.remove(path + ".part")
                    ls = self.db.all("SELECT * FROM lists WHERE shop=?", shop)
                    self.export_note.append(f"{SHOP[shop]}: no file, nothing is crawled. " + ("No category was added: Price drops, " + SHOP[shop] + ", Crawl everything." if not ls else
                                            f"{len(ls)} categories, {sum(1 for x in ls if x['active'])} switched on, crawler {'running' if self.crawling else 'STOPPED'}, {sum(1 for x in ls if x['error'])} with an error" + next((f" ({x['error']})" for x in ls if x["error"]), "")))
        finally:
            c.close()
        return out

    def track_list(self, lid, on):
        """Track products of one category on the Products page (stock and price at your pincodes), or stop that. -> how many are there now"""
        L = self.db.one("SELECT * FROM lists WHERE id=?", lid)
        if not L:
            raise ValueError("Category not found.")
        self.db.run("UPDATE lists SET track=? WHERE id=?", int(bool(on)), lid)
        if on:
            self.sync_phones(L["shop"])
        else:
            self.drop_untracked()
        return self.db.one("SELECT COUNT(*) n FROM products WHERE auto=2")["n"]

    def drop_untracked(self):
        """Category products whose category is no longer tracked leave the Products page."""
        gone = "SELECT id FROM products WHERE auto=2 AND NOT EXISTS (SELECT 1 FROM list_items i JOIN lists l ON l.id=i.list WHERE i.slug=products.slug AND l.shop=products.shop AND l.track=1)"
        with self.sync_lock:
            for t in ("state", "best", "prices", "offers"):
                self.db.run(f"DELETE FROM {t} WHERE pid IN ({gone})")
            self.db.run(f"DELETE FROM products WHERE id IN ({gone})")

    def add(self, text):
        """-> (product, is it new). The shop is asked first, so a wrong link is never saved."""
        k = parse_link(text)
        if not k or k["kind"] != "product":
            raise ValueError("Send a product link from reliancedigital.in or jiomart.com (it has /product/ in it).")
        with self.add_lock:
            old = self.db.one("SELECT id FROM products WHERE shop=? AND slug=?", k["shop"], k["slug"])
            if old:
                self.db.run("UPDATE products SET auto=0, aff=COALESCE(aff,?) WHERE id=?", affiliate(k["url"]), old["id"])      # a 5G-tracker phone the person adds becomes their own product
                return self.product(old["id"]), False
            info = (self.rd if k["shop"] == "rd" else self.jm).info(k["slug"])
            if info is None:
                raise ValueError(f"{SHOP[k['shop']]} has no such product. Open it on the site and copy the link again.")
            if k["shop"] == "rd" and not info["article"]:
                raise ValueError("Reliance Digital gave no article number for this product, so its stock can't be checked.")
            pid = self.next_id(k["shop"])
            pins, _ = read_pins(env("DEFAULT_PINCODES", "125001"))
            self.db.run("INSERT INTO products(id,shop,slug,url,title,image,aff,extra,ways,pins,created) VALUES(?,?,?,?,?,?,?,?,?,?,?)", pid, k["shop"], k["slug"], k["url"],
                        clean_title(info["title"] or k["slug"].replace("-", " ").title()), info["image"], affiliate(k["url"]), json.dumps({x: info.get(x) for x in ("article", "size")}),
                        "rd" if k["shop"] == "rd" else "jm,jq", json.dumps(pins), time.time())
        log(f"added {pid} {info['title']}")
        return self.product(pid), True

    def edit(self, pid, pins=None, ways=None, target=False, active=None):
        p = self.product(pid)
        if not p:
            raise ValueError(f"{pid} not found.")
        if pins is not None:
            if not pins:
                raise ValueError("Give at least one pincode.")
            self.db.run("UPDATE products SET pins=? WHERE id=?", json.dumps(pins), p["id"])
            keep = ",".join("?" * len(pins))
            self.db.run(f"DELETE FROM state WHERE pid=? AND pin NOT IN ({keep})", p["id"], *pins)
        if ways is not None:
            ways = [w for w in (["rd"] if p["shop"] == "rd" else ["jm", "jq"]) if w in ways]
            if not ways:
                raise ValueError("Choose JioMart, Quick or both.")
            self.db.run("UPDATE products SET ways=? WHERE id=?", ",".join(ways), p["id"])
            self.db.run(f"DELETE FROM state WHERE pid=? AND way NOT IN ({','.join('?' * len(ways))})", p["id"], *ways)
        if target is not False:
            self.db.run("UPDATE products SET target=? WHERE id=?", float(target) if target else None, p["id"])
            self.db.run("UPDATE best SET hit=0 WHERE pid=?", p["id"])
        if active is not None:
            self.db.run("UPDATE products SET active=? WHERE id=?", int(active), p["id"])
            if active:                                        # a fresh start: what is in stock right now is announced once
                self.db.run("DELETE FROM state WHERE pid=?", p["id"])
                self.wake.set()
        return self.product(p["id"])

    def delete(self, pid):
        for t in ("state", "best", "prices", "offers"):
            self.db.run(f"DELETE FROM {t} WHERE pid=?", pid)
        self.db.run("DELETE FROM products WHERE id=?", pid)

    # ---- checking
    def rd_product(self, p, keep=60):
        """Price and Buy switch of a Reliance product: one call for all its pincodes."""
        with self.add_lock:
            gate = self.gates.setdefault(p["slug"], threading.Lock())
        with gate:                                            # many pincodes start together: only the first one asks
            m = self.rd_info.get(p["slug"])
            if m and time.time() - m[0] < keep:
                return m[1]
            i = self.rd.info(p["slug"])
            if i is None:
                raise ShopError("the product page is gone (404)")
            self.rd_info[p["slug"]] = (time.time(), i)
        if i["title"] and (clean_title(i["title"]) != p["title"] or (i["image"] and i["image"] != p["image"])):
            self.db.run("UPDATE products SET title=?, image=COALESCE(?,image) WHERE id=?", clean_title(i["title"]), i["image"], p["id"])
        return i

    def look(self, way, ps, pin):
        """Checks products ps at one pincode, one way of buying. -> {pid: row}; a row of None = no Quick store there."""
        if way == "rd":
            out = {}
            for p in ps:
                m = self.db.one("SELECT price, mrp, ok FROM list_items WHERE slug=? ORDER BY seen DESC LIMIT 1", p["slug"]) if p["auto"] else None
                i = {"article": p["extra"].get("article"), "price": m["price"], "mrp": m["mrp"], "buy": bool(m["ok"])} if m else self.rd_product(p)      # 5G tracker: the crawl already has the price
                r = self.rd.stock(i["article"] or p["extra"].get("article"), pin)
                r.update(price=i["price"], mrp=i["mrp"], available=r["available"] and i["buy"])
                out[p["id"]] = r
            return out
        got = self.jm.prices([(p["slug"], p["extra"].get("size") or "OS") for p in ps], pin, way == "jq")
        if way == "jq":
            self.save_quick(pin)
        out = {p["id"]: (got or {}).get(p["slug"]) for p in ps}
        for p in ps:                                          # JioMart gives the Quick store's answer where Quick sells the product: count it once, under Quick
            r = out[p["id"]]
            if way == "jm" and "jq" in p["ways"] and r and r["available"] and r.get("by_quick"):
                out[p["id"]] = shops.row(delivery="Sold by Quick here")
        return out

    def save_quick(self, pin):
        for s in (self.jm.quick.get(str(pin)) or (0, []))[1]:
            if (s["id"], s["dept"]) not in self._seen_quick:
                self._seen_quick.add((s["id"], s["dept"]))
                self.db.run("INSERT OR REPLACE INTO quick VALUES(?,?,?,?,?,?,?,?,?,?)", s["id"], s["dept"] or "", s["name"], s["city"], s["pin"], s["lat"], s["lon"], s["open"], s["close"], time.time())

    def pool(self, shop):
        """Workers stay alive between rounds, so their connections to the shop stay open."""
        n = int(self.get("workers"))
        if self.pools.get(shop, (0,))[0] != n:
            old = self.pools.get(shop)
            self.pools[shop] = (n, ThreadPoolExecutor(n, thread_name_prefix=shop))
            if old:
                old[1].shutdown(wait=False)
        return self.pools[shop][1]

    def check(self, ps):
        """One round. Every pincode is one job; JioMart takes 10 products in one call. Alerts go out after the round, one per product."""
        jobs, fresh = [], collections.defaultdict(list)
        by = collections.defaultdict(list)
        for p in ps:
            for w in p["ways"]:
                for pin in p["pins"]:
                    by[(w, pin)].append(p)
        for (w, pin), group in by.items():
            size = 1 if w == "rd" else 10
            jobs += [(w, group[i:i + size], pin) for i in range(0, len(group), size)]
        lock, bad = threading.Lock(), {}

        def one(job):
            w, group, pin = job
            try:
                got = self.look(w, group, pin)
            except ShopError as e:
                with lock:
                    for p in group:
                        bad[p["id"]] = f"{SHOP[w]}, {pin}: {e}"
                return
            except Exception as e:
                log(f"[error] {w} {pin}: {e!r}")
                with lock:
                    for p in group:
                        bad[p["id"]] = f"{SHOP[w]}, {pin}: {type(e).__name__}"
                return
            with lock:
                for p in group:
                    fresh[(p["id"], w)].append((pin, got.get(p["id"])))
        if jobs:
            list(self.pool(ps[0]["shop"]).map(one, jobs))
        now_ps = {p["id"]: p for p in self.products("shop=?", ps[0]["shop"])} if ps else {}
        for p in ps:
            self.db.run("UPDATE products SET checked=?, error=? WHERE id=?", time.time(), bad.get(p["id"]), p["id"])
            q = now_ps.get(p["id"])
            for w in p["ways"]:
                if q and fresh.get((p["id"], w)):
                    self.settle(q, w, fresh[(p["id"], w)])
        return len(jobs), len(bad)

    def settle(self, p, w, rows):
        """Saves one product's new answers and decides which alerts to send."""
        now, back, repeat, auto = time.time(), [], self.get("repeat_min") * 60 * (not p["auto"]), p["auto"]
        # 5G tracker (hundreds of phones): the first answers are saved silently, and "in stock" is sent only when the phone was sold out at ALL its pincodes
        quiet = auto and (not self.db.one("SELECT 1 FROM state WHERE pid=? AND way=?", p["id"], w) or bool(self.db.one("SELECT 1 FROM state WHERE pid=? AND way=? AND available=1", p["id"], w)))
        for pin, r in rows:
            old = self.db.one("SELECT * FROM state WHERE pid=? AND way=? AND pin=?", p["id"], w, pin)
            r = r or shops.row(delivery="No Quick store here")
            ok, miss, sent, since = r["available"], 0, (old or {}).get("sent"), (old or {}).get("since") or now
            if old and old["available"] and not ok and not old["misses"]:
                self.db.run("UPDATE state SET misses=1, checked=? WHERE pid=? AND way=? AND pin=?", now, p["id"], w, pin)      # one odd answer does not count as sold out
                continue
            if not old or bool(old["available"]) != ok:
                since = now
            if ok and p["active"] and not quiet and (old or not auto) and (not old or not old["available"] or (repeat and now - (sent or 0) >= repeat)):
                back.append((pin, r))
                sent = now
            self.db.run("INSERT OR REPLACE INTO state VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)", p["id"], w, pin, int(ok), r["price"] or (old or {}).get("price"), r["mrp"] or (old or {}).get("mrp"), r["qty"], r["delivery"], r["store_name"] or r["store"], since, now, miss, sent)
        live = self.db.all("SELECT * FROM state WHERE pid=? AND way=? AND available=1 AND price IS NOT NULL ORDER BY price", p["id"], w)
        price = live[0]["price"] if live else None
        drop, new_hit = None, False
        if price:
            b = self.db.one("SELECT * FROM best WHERE pid=? AND way=?", p["id"], w)
            last = self.db.one("SELECT price FROM prices WHERE pid=? AND way=? ORDER BY at DESC LIMIT 1", p["id"], w)
            if not last or last["price"] != price:
                self.db.run("INSERT INTO prices VALUES(?,?,?,?)", p["id"], w, now, price)
            # the reference only goes UP when no pincode has the lower price any more; a cheap pincode that sells out for a while is not a price rise
            known = self.db.one("SELECT MIN(price) m FROM state WHERE pid=? AND way=? AND price IS NOT NULL AND (available=1 OR since>?)", p["id"], w, now - 3 * 86400)["m"]
            base, low, low_at, hit = (b["base"], b["low"], b["low_at"], b["hit"]) if b else (price, price, now, 0)
            if known > base:
                base = known
            elif price < base and (base - price) / base * 100 >= self.get("list_drop_pct" if auto else "drop_pct"):
                drop, base = (base, price, low, low_at), price
            at_target = bool(p["target"] and price <= p["target"])
            new_hit = at_target and not hit
            if price < low:
                low, low_at = price, now
            self.db.run("INSERT OR REPLACE INTO best VALUES(?,?,?,?,?,?)", p["id"], w, base, low, low_at, int(at_target))
        if not p["active"]:
            return
        if drop:                                              # one message per round: it already names every pincode that has it
            self.alert("drop", p, w, live, drop=drop, target=new_hit)
        elif back:
            self.alert("stock", p, w, [dict(r, pin=pin) for pin, r in back], target=new_hit)
        elif new_hit:
            self.alert("target", p, w, live)

    # ---- alerts
    def alert(self, kind, p, w, rows, drop=None, target=False):
        e = lambda s: html.escape(str(s))  # noqa: E731
        head = {"stock": "🟢 <b>STOCK ALERT: ", "drop": "📉 <b>PRICE DROP: ", "target": "🎯 <b>TARGET PRICE: "}[kind] + SHOP[w] + "</b>"
        price, mrp = min((r["price"] for r in rows if r["price"]), default=None), next((r["mrp"] for r in rows if r["mrp"]), None)
        t = [head, "", f"📦 <b>{e(p['title'])}</b>", f"🆔 <code>{p['id']}</code>"]
        if drop:
            was, new, low_, low_at = drop
            t.append(f"💰 <b>{inr(new)}</b> (was {inr(was)}, down {inr(was - new)} / {(was - new) / was * 100:.0f}%)")
            t.append("🏆 Lowest price so far" if new <= low_ else f"📊 Lowest so far: {inr(low_)} on {now_str(low_at)[:6]}")
        elif price:
            t.append(f"💰 {inr(price)}" + (f"  (MRP {inr(mrp)}, {(1 - price / mrp) * 100:.0f}% off)" if mrp and mrp > price else ""))
        if kind == "target" or target:
            t.append(f"🎯 Your target: {inr(p['target'])}")
        for r in rows[:15]:
            t.append(f"📍 {e(place_name(r['pin']))}" + (f" · {inr(r['price'])}" if r["price"] and r["price"] != price else "") + (f" · {r['qty']} left" if r["qty"] and w != "rd" else "") + (f"\n🚚 {e(r['delivery'])}" if r["delivery"] else ""))
        if len(rows) > 15:
            t.append(f"… and {len(rows) - 15} more pincodes")
        if not p["aff"]:
            p["aff"] = affiliate(p["url"])
            self.db.run("UPDATE products SET aff=? WHERE id=?", p["aff"], p["id"])
        t += ["", f"🔗 {e(p['aff'])}"]
        self.push(kind, p["id"], w, p["title"], "\n".join(t), p["url"])

    def push(self, kind, pid, w, title, text, url):
        r = self.db.run("INSERT INTO alerts(at,kind,pid,way,title,text,url,sent) VALUES(?,?,?,?,?,?,?,0)", time.time(), kind, pid, w, title, text, url)
        self.outbox.append((r.lastrowid, w, text))
        log(f"[{kind}] {SHOP[w]} {pid or ''} {title}")

    # ---- offers
    def check_offers(self, p):
        """Reads one product's offers, saves them, and sends the new or bigger ones. The first look is silent."""
        shop = p["shop"]
        m = self.db.one("SELECT * FROM list_items WHERE slug=? ORDER BY seen DESC LIMIT 1", p["slug"]) or {}
        st = self.db.one("SELECT MIN(price) price FROM state WHERE pid=? AND price IS NOT NULL", p["id"]) or {}
        price, code = st.get("price") or m.get("price"), p["extra"].get("article") or m.get("code")
        cat, brand = m.get("cat") or p["extra"].get("cat"), m.get("brand") or p["extra"].get("brand")
        if shop == "rd" and not price:
            price = self.rd_product(p)["price"]
        if shop == "jm" and not (code and cat and brand):
            c = self.jm._api("GET", f"/catalog/v1.0/products/{p['slug']}/detail") or {}
            code, cat, brand = code or c.get("item_code"), ((c.get("categories") or [{}])[0] or {}).get("uid"), (c.get("brand") or {}).get("uid")
            self.db.run("UPDATE products SET extra=? WHERE id=?", json.dumps(dict(p["extra"], article=code, cat=cat, brand=brand)), p["id"])
        if not code:
            raise ShopError("no article number for this product")
        now_ = (self.rd if shop == "rd" else self.jm).offers(p["slug"], code, price, cat, brand)
        old = self.db.one("SELECT * FROM offers WHERE pid=?", p["id"])
        before = {o["code"]: o for o in json.loads(old["data"] or "[]")} if old and old["data"] is not None else None
        seen = {o["code"]: o for o in now_}
        gone = [dict(o, gone=o.get("gone") or time.time()) for c, o in (before or {}).items() if c not in seen and time.time() - (o.get("gone") or time.time()) < 6 * 3600]      # an offer that blinks off and on is not new
        self.db.run("INSERT OR REPLACE INTO offers VALUES(?,?,?,NULL)", p["id"], time.time(), json.dumps(now_ + gone, ensure_ascii=False))
        if before is None or not p["active"]:
            return now_
        fresh = []
        for o in now_:
            b = before.get(o["code"])
            longer = b and o["kind"] == "emi" and (o.get("months") or 0) > (b.get("months") or 0)
            if not b and (o["kind"] == "emi" or (o["amount"] or 0) >= self.get("offer_rs")):
                fresh.append(("New", o))
            elif b and (longer or (o["amount"] or 0) - (b["amount"] or 0) >= max(1, self.get("offer_rs"))):
                fresh.append(("Increased", o))
        if fresh and self.db.one("SELECT 1 FROM state WHERE pid=? AND available=1", p["id"]):
            self.offer_alert(p, price, fresh, now_)
        return now_

    def offer_alert(self, p, price, fresh, every):
        e, w = lambda s: html.escape(str(s)), "rd" if p["shop"] == "rd" else "jm"  # noqa: E731
        t = [f"🏷 <b>NEW OFFER: {SHOP[w]}</b>", "", f"📦 <b>{e(p['title'])}</b>", f"🆔 <code>{p['id']}</code>", f"💰 {inr(price)}"]
        for word, o in fresh[:8]:
            t.append(("💳 " if o["kind"] in ("bank", "emi") else "🎟 ") + f"<b>{word}:</b> {e(o['text'])}" + (f" ({inr(o['amount'])} off)" if o["amount"] and o["kind"] == "bank" else "") + (f"\n     Blocked on card: {inr(o['blocked'])}" if o.get("blocked") else ""))
        if len(fresh) > 8:
            t.append(f"… and {len(fresh) - 8} more")
        aff = p["aff"] or affiliate(p["url"])
        self.db.run("UPDATE products SET aff=? WHERE id=?", aff, p["id"])
        self.push("offer", p["id"], w, p["title"], "\n".join(t + ["", f"🔗 {e(aff)}"]), p["url"])

    def offer_loop(self, shop):
        while True:
            every = self.get("offers_min") * 60
            ps = [] if self.paused or not every else [p for p in self.products("shop=? AND active=1 AND id NOT IN (SELECT pid FROM offers WHERE at>?)", shop, time.time() - every)]
            if not ps:
                time.sleep(10)
                continue
            bad = collections.Counter()

            def one(p):
                try:
                    self.check_offers(p)
                except Exception as e:
                    bad[str(e)[:120] or type(e).__name__] += 1
                    self.db.run("INSERT INTO offers VALUES(?,?,NULL,?) ON CONFLICT(pid) DO UPDATE SET at=excluded.at, error=excluded.error", p["id"], time.time(), str(e)[:200])
            t0 = time.time()
            with ThreadPoolExecutor(max(1, min(10, int(self.get("workers"))))) as ex:
                list(ex.map(one, ps))
            log(f"[offers] {SHOP[shop]}: {len(ps)} products, {time.time() - t0:.0f}s" + (f", {sum(bad.values())} failed: {bad.most_common(1)[0][0]}" if bad else ""))

    # ---- where is it available?
    def scan(self, pid, way, scope):
        p = self.product(pid)
        if not p or way not in ("rd", "jm", "jq") or (way == "rd") != (p["shop"] == "rd"):
            raise ValueError("Choose a product and a shop that sells it.")
        scope = (scope or "all").strip()
        pins, bad = (list(LOCATIONS), []) if scope.lower() == "all" else read_pins(scope)
        if not pins:
            raise ValueError("No pincode or city understood" + (": " + ", ".join(bad[:5]) if bad else "") + ".")
        with self.scan_lock:
            if self.db.one("SELECT 1 FROM scans WHERE status='running' AND pid=? AND way=?", p["id"], way):
                raise ValueError("A search for this product is already running.")
            sid = self.db.run("INSERT INTO scans(pid,way,scope,at,total,status) VALUES(?,?,?,?,?,'running')", p["id"], way, "All India" if scope.lower() == "all" else scope[:200], time.time(), len(pins)).lastrowid
        threading.Thread(target=self._scan, args=(sid, p, way, pins), daemon=True).start()
        return sid

    def _scan(self, sid, p, way, pins):
        log(f"[where] {p['id']} {SHOP[way]}: {len(pins)} pincodes")

        def one(pin):
            if sid in self.stop_scan:
                return
            city = (LOCATIONS.get(pin) or [0, ""])[1]
            try:
                r, note = self.look(way, [p], pin)[p["id"]], ""
                if r is None:
                    r, note = shops.row(), "No Quick store" if way == "jq" else "Pincode not served"
                if not r["available"] and r["delivery"]:
                    note = r["delivery"]
                self.db.run("INSERT OR REPLACE INTO hits VALUES(?,?,?,?,?,?,?,?,?)", sid, pin, city, int(r["available"]), r["price"], r["qty"], r["delivery"], r["store_name"] or r["store"], note)
                self.db.run("UPDATE scans SET done=done+1, found=found+? WHERE id=?", int(r["available"]), sid)
            except Exception as e:
                self.db.run("INSERT OR REPLACE INTO hits VALUES(?,?,?,NULL,NULL,NULL,NULL,NULL,?)", sid, pin, city, str(e)[:120])
                self.db.run("UPDATE scans SET done=done+1, errors=errors+1 WHERE id=?", sid)
        try:
            with ThreadPoolExecutor(int(self.get("workers"))) as ex:
                list(ex.map(one, pins))
        finally:
            self.db.run("UPDATE scans SET status=?, done_at=? WHERE id=?", "stopped" if sid in self.stop_scan else "done", time.time(), sid)
            self.stop_scan.discard(sid)
            s = self.db.one("SELECT * FROM scans WHERE id=?", sid)
            log(f"[where] {p['id']} {SHOP[way]}: in stock at {s['found']} of {s['done']} pincodes, {s['errors']} failed")

    def scan_text(self, sid):
        s = self.db.one("SELECT * FROM scans WHERE id=?", sid)
        p = self.product(s["pid"]) or {"title": s["pid"], "id": s["pid"], "url": ""}
        rows = self.db.all("SELECT * FROM hits WHERE scan=? AND available=1 ORDER BY city, pin", sid)
        t = [f"📍 <b>WHERE AVAILABLE: {SHOP[s['way']]}</b>", "", f"📦 <b>{html.escape(p['title'])}</b>", f"🆔 <code>{p['id']}</code>",
             f"✅ In stock at <b>{s['found']}</b> of {s['done'] - s['errors']} pincodes checked" + (f" ({s['errors']} could not be checked)" if s["errors"] else "")]
        prices = [r["price"] for r in rows if r["price"]]
        if prices:
            t.append(f"💰 {inr(min(prices))}" + (f" to {inr(max(prices))}" if max(prices) != min(prices) else ""))
        t.append("")
        by = collections.defaultdict(list)
        for r in rows:
            by[r["city"] or "Other"].append(r["pin"])
        for city, pins in sorted(by.items(), key=lambda x: -len(x[1]))[:40]:
            t.append(f"<b>{html.escape(city)}</b>: " + ", ".join(pins[:8]) + (f" +{len(pins) - 8}" if len(pins) > 8 else ""))
        if len(by) > 40:
            t.append(f"… and {len(by) - 40} more cities (full list on the dashboard)")
        return "\n".join(t)

    # ---- crawler: price drops across a whole category / collection / search
    def categories(self, shop, fresh=False):
        """The shop's category list, read from the site and kept for a day."""
        r = self.db.one("SELECT v FROM settings WHERE k=?", "cats2_" + shop)
        old = json.loads(r["v"]) if r else None
        if old and not fresh and time.time() - old["at"] < 86400:
            return old["rows"]
        try:
            rows = (self.rd if shop == "rd" else self.jm).categories()
        except ShopError:
            if old:
                return old["rows"]                            # yesterday's list is better than none
            raise
        phone = lambda c: 0 if re.match(r"smart ?phones?$", c["name"], re.I) else 1 if re.match(r"mobiles", c["name"], re.I) else 2  # noqa: E731
        rows.sort(key=lambda c: (phone(c), c["group"] == "Whole departments", -(c["count"] or 0)))
        self.db.run("INSERT OR REPLACE INTO settings VALUES(?,?)", "cats2_" + shop, json.dumps({"at": time.time(), "rows": rows}))
        return rows

    def add_list(self, text, name=None):
        k = parse_link(text)
        if not k or k["kind"] != "list":
            raise ValueError("This page is not a product list. Open a category until you see the products with Filter and Sort, then copy that link (it has /products or /collection/ in it).")
        if self.db.one("SELECT 1 FROM lists WHERE url=?", k["url"]):
            raise ValueError("This is already being crawled.")
        if not name:
            if not (self.rd if k["shop"] == "rd" else self.jm).listing(k["url"], None)[0]:
                raise ValueError("The shop returned no products for this link.")
            name = (k["slug"] or re.sub(r"[?&]?(\w+)=", r" ", k["url"].split("?", 1)[-1])).replace("-", " ").replace("+", " ").replace("%20", " ").strip()
            name = re.sub(r"\s+sku$", "", name, flags=re.I).title()
        i = self.db.run("INSERT INTO lists(shop,url,name) VALUES(?,?,?)", k["shop"], k["url"], name[:80]).lastrowid
        self.wake_lists.set()
        return i

    def crawl(self, shop, urls):
        """Starts the crawl of the chosen categories. -> how many are new"""
        names, n = {c["url"]: c for c in self.categories(shop)}, 0
        for u in urls:
            if u in names and not self.db.one("SELECT 1 FROM lists WHERE url=?", u):
                self.add_list(u, names[u]["name"])
                n += 1
        return n

    def crawl_all(self, shop):
        """The whole shop. JioMart: its middle level (that covers everything once); a very big one also gets its small categories, because one list ends after "Pages per category"."""
        cats = self.categories(shop)
        if shop == "jm":
            top, deep = [c for c in cats if "l2_category=" in c["url"]], self.get("list_pages") * 12
            big = {c["name"] for c in top if (c["count"] or 0) > deep}
            cats = [c for c in cats if "smartphones-l3" in c["url"]] + top + [c for c in cats if "l3_category=" in c["url"] and c["group"] in big and "smartphones-l3" not in c["url"]]
        return self.crawl(shop, [c["url"] for c in cats])

    def crawl_on(self, on):
        self.crawling = bool(on)
        self.db.run("INSERT OR REPLACE INTO settings VALUES('crawling',?)", "1" if on else "0")
        log("crawler " + ("running" if on else "stopped"))
        self.wake_lists.set()

    def check_list(self, L):
        shop, page, seen, drops, now = self.rd if L["shop"] == "rd" else self.jm, None, set(), [], time.time()
        first, limit, rupees, ended = not L["checked"], self.get("list_drop_pct"), self.get("list_drop_rs"), False
        for _ in range(int(self.get("list_pages"))):
            row = self.db.one("SELECT active FROM lists WHERE id=?", L["id"])
            if not self.crawling or self.paused or not row or not row["active"]:
                break                                         # stopped or deleted while running
            rows, page, total = shop.listing(L["url"], page)
            new = {r["slug"]: r for r in rows if r["slug"] not in seen}
            seen.update(new)
            old = {o["slug"]: o for o in self.db.all(f"SELECT * FROM list_items WHERE list=? AND slug IN ({','.join('?' * len(new))})", L["id"], *new)} if new else {}
            save = []
            for r in new.values():
                o = old.get(r["slug"])
                base, low, prev, changed = (o["base"], o["low"], o["prev"], o["changed"]) if o else (r["price"], r["price"], None, None)
                if o and o["price"] != r["price"]:
                    prev, changed = o["price"], now
                if r["price"] > base:
                    base = r["price"]
                elif r["price"] < base and (base - r["price"]) / base * 100 >= limit and base - r["price"] >= rupees:
                    if r["ok"]:
                        drops.append((r, base, low))
                    base = r["price"]
                save.append((L["id"], r["slug"], clean_title(r["title"]), r["url"], r["image"], r["price"], r["mrp"], base, min(low, r["price"]), prev, changed, now, r.get("code"), int(r["ok"]), r.get("cat"), r.get("brand"), r.get("bname"), r.get("c1"), r.get("c2")))
            with self.db.lock, self.db.c:
                self.db.c.executemany("INSERT OR REPLACE INTO list_items(list,slug,title,url,image,price,mrp,base,low,prev,changed,seen,code,ok,cat,brand,bname,c1,c2) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)", save)
                self.db.c.execute("UPDATE lists SET done=?, total=? WHERE id=?", (len(seen), max(total, len(seen)), L["id"]))
            if not page or not new:                           # a page with nothing new = the end (or the shop repeats itself)
                ended = True
                break
        else:
            ended = True
        if ended:
            self.db.run("UPDATE lists SET checked=?, tried=?, items=?, error=? WHERE id=?", time.time(), time.time(), len(seen), None if seen else "the shop returned no products", L["id"])
        if self.is_phone_list(L) or L["track"]:
            self.sync_phones(L["shop"])
        drops.sort(key=lambda d: (d[0]["price"] - d[1]) / d[1])
        fresh = []
        for d in ([] if first else drops):                    # the same product can be in two lists, or be tracked on its own: one alert only
            k = (L["shop"], d[0]["slug"])
            if self.told.get(k) != d[0]["price"] and not self.db.one("SELECT 1 FROM products WHERE shop=? AND slug=? AND active=1", *k):
                self.told[k] = d[0]["price"]
                fresh.append(d)
        for r, was, low in fresh[:10]:
            e = html.escape
            self.push("drop", None, L["shop"], clean_title(r["title"]), "\n".join([
                f"📉 <b>PRICE DROP: {SHOP[L['shop']]}</b>", "", f"📦 <b>{e(clean_title(r['title']))}</b>",
                f"💰 <b>{inr(r['price'])}</b> (was {inr(was)}, down {inr(was - r['price'])} / {(was - r['price']) / was * 100:.0f}%)",
                "🏆 Lowest price so far" if r["price"] <= low else f"📊 Lowest so far: {inr(low)}", f"🗂 {e(L['name'])}", "", f"🔗 {e(affiliate(r['url']))}"]), r["url"])
        if len(fresh) > 10:
            self.push("drop", None, L["shop"], f"{len(fresh) - 10} more drops in {L['name']}", f"📉 {len(fresh) - 10} more price drops in <b>{html.escape(L['name'])}</b>. See them on the dashboard, Price drops page.", L["url"])
        log(f"[crawl] {SHOP[L['shop']]} {L['name']}: {len(seen)} products, {len(drops)} drops" + (" (first round, prices saved)" if first else "") + ("" if ended else ", stopped early"))

    # ---- loops
    def loop(self, shop):
        while True:
            self.wake.clear()
            t0, ps = time.time(), self.products("active=1 AND shop=?", shop)
            if ps and not self.paused:
                try:
                    n, bad = self.check(ps)
                    self.round[shop] = {"at": time.time(), "took": round(time.time() - t0, 1), "products": len(ps), "calls": n, "failed": bad}
                    log(f"[{SHOP[shop]}] {len(ps)} products, {n} calls, {time.time() - t0:.1f}s" + (f", {bad} products with a failed check: {self.clients[shop].stats['last_error']}" if bad else ""))
                except Exception as e:
                    log(f"[error] {shop} round: {e!r}")
            self.wake.wait(max(1.0, self.get("cycle_s") - (time.time() - t0)))

    def next_list(self, shop):
        """New categories first, then the one waiting longest. After a failure a category rests 5 minutes."""
        now = time.time()
        for L in sorted(self.db.all("SELECT * FROM lists WHERE active=1 AND shop=? ORDER BY checked IS NOT NULL, checked, id", shop), key=lambda L: not self.is_phone_list(L)):      # phones never wait behind hundreds of other categories
            if L["id"] not in self.busy.values() and (not L["checked"] or now - L["checked"] >= (min(3, self.get("list_min")) if self.is_phone_list(L) else self.get("list_min")) * 60) and (not L["error"] or now - (L["tried"] or 0) >= 300):
                return L

    def list_loop(self, shop, worker=0):
        me = f"{shop}{worker}"
        while True:
            self.wake_lists.clear()
            with self.scan_lock:                              # two workers never take the same category
                L = None if self.paused or not self.crawling or worker >= self.get("crawlers") else self.next_list(shop)
                if L:
                    self.busy[me] = L["id"]
            if L:
                try:
                    self.check_list(L)
                except Exception as e:
                    self.db.run("UPDATE lists SET error=?, tried=? WHERE id=?", str(e)[:200] or type(e).__name__, time.time(), L["id"])
                    log(f"[crawl] {L['name']} failed: {e}")
                self.busy.pop(me, None)
                continue
            if worker:
                self.wake_lists.wait(10)
                continue
            self.db.run("DELETE FROM alerts WHERE at<?", time.time() - 60 * 86400)
            self.db.run("DELETE FROM hits WHERE scan IN (SELECT id FROM scans WHERE at<?)", time.time() - 30 * 86400)
            self.wake_lists.wait(10)

    def send_loop(self):
        tries = 0
        while True:
            if not self.outbox:
                time.sleep(0.5)
                continue
            aid, w, text = self.outbox[0]
            ok, wait = tg_group(w, text)
            tries = tries + 1 if wait else 0
            if wait and tries < 60:
                time.sleep(min(60, wait))
                continue                                      # Telegram asked to slow down: the same message again, nothing is lost
            self.outbox.popleft()
            if ok:
                self.db.run("UPDATE alerts SET sent=1 WHERE id=?", aid)
            time.sleep(1.1)


# ============================================================ links and titles
def clean_title(t):
    return re.sub(r"\s*,?\s*Mobile Phone\s*$", "", str(t or ""), flags=re.I).strip(" ,") or "Product"


def affiliate(url):
    """EarnKaro link; the normal link when there is no token or EarnKaro does not answer."""
    if not env("EARNKARO_TOKEN"):
        return url
    try:
        r = requests.post("https://ekaro-api.affiliaters.in/api/converter/public", json={"deal": url, "convert_option": "convert_only"}, headers={"Authorization": "Bearer " + env("EARNKARO_TOKEN")}, timeout=20)
        d = r.json()
        m = re.search(r"https?://\S+", d["data"]) if isinstance(d.get("data"), str) else None
        got = m.group(0) if m else next((v for v in (shops.find(d, k) for k in ("convertedLink", "converted_link", "affiliate_link", "short_url")) if isinstance(v, str) and v.startswith("http")), None)
        if got:
            return got
        log(f"[earnkaro] no link in the answer: {str(d)[:150]}")
    except Exception as e:
        log(f"[earnkaro] {type(e).__name__}")
    return url


# ============================================================ telegram
def tg(token, method, payload, timeout=20):
    try:
        return requests.post(f"https://api.telegram.org/bot{token}/{method}", json=payload, timeout=timeout).json()
    except Exception as e:
        return {"ok": False, "description": type(e).__name__}      # never the full error: it would print the token


def tg_target(w):
    """Token, chat and topic for a shop. Quick uses JioMart's when it has none of its own."""
    k = {"rd": "RD", "jm": "JM", "jq": "QUICK"}[w]
    g = lambda n: env(f"{k}_{n}") or (env(f"JM_{n}") if w == "jq" else "")  # noqa: E731
    return g("BOT_TOKEN"), g("CHAT_ID"), g("TOPIC_ID")


def tg_group(w, text):
    """-> (sent, seconds to wait before trying again)"""
    token, chat, topic = tg_target(w)
    if not (token and chat):
        return False, 0
    body = {"chat_id": chat, "text": text[:4000], "parse_mode": "HTML", "disable_web_page_preview": True}
    if topic.isdigit() and int(topic):
        body["message_thread_id"] = int(topic)
    r = tg(token, "sendMessage", body)
    if not r.get("ok"):
        wait = (r.get("parameters") or {}).get("retry_after")
        if wait or "error_code" not in r:                     # no error code = Telegram was not reached
            return False, wait or 10
        log(f"[telegram] not sent: {r.get('description')}")
    return bool(r.get("ok")), 0


HELP = """🤖 <b>Jio Radar</b>

Send a product link from JioMart or Reliance Digital, then:

/add JM001 125001,110001 - start tracking (pincodes or a city)
/remove JM001 - stop tracking
/check JM001 - check it now
/where JM001 - all India: where is it available
/where JM001 delhi - only one city or some pincodes
/target JM001 15000 - alert at this price (0 = off)
/offers JM001 - bank offers, No Cost EMI, coupons
/quick JM001 on - JioMart Quick too (on / off / only)
/crawl - crawl a whole category for price drops
/list - all products
/active - what is being tracked"""


class Bot(threading.Thread):
    def __init__(self, eng, token):
        super().__init__(daemon=True)
        self.e, self.token, self.wait = eng, token, {}

    def say(self, chat, text):
        for i in range(0, len(text), 3900):
            r = tg(self.token, "sendMessage", {"chat_id": chat, "text": text[i:i + 3900], "parse_mode": "HTML", "disable_web_page_preview": True})
            if not r.get("ok"):
                tg(self.token, "sendMessage", {"chat_id": chat, "text": re.sub(r"<[^>]+>", "", text[i:i + 3900])})

    def run(self):
        off = 0
        while True:
            r = tg(self.token, "getUpdates", {"offset": off, "timeout": 25, "allowed_updates": ["message"]}, 35)
            if not r.get("ok"):
                log(f"[telegram] bot: {r.get('description')}")
                time.sleep(10)
                continue
            for u in r["result"]:
                off = u["update_id"] + 1
                m = u.get("message") or {}
                if (m.get("chat") or {}).get("type") == "private" and m.get("text"):
                    threading.Thread(target=self.handle, args=(m["chat"]["id"], m["text"].strip()), daemon=True).start()

    def handle(self, chat, text):
        admins = re.findall(r"\d+", env("TELEGRAM_ADMINS"))
        if str(chat) not in admins:
            return self.say(chat, f"Your Telegram id is <code>{chat}</code>. Add it to TELEGRAM_ADMINS in .env to use this bot.")
        try:
            self.command(chat, text)
        except (ValueError, ShopError) as e:
            self.say(chat, f"❌ {html.escape(str(e))}")
        except Exception as e:
            log(f"[error] bot: {e!r}")
            self.say(chat, "❌ Something went wrong. Details are in the log.")

    def command(self, chat, text):
        w, E = text.split(), self.e
        cmd, a = w[0].split("@")[0].lower(), w[1:]
        if not cmd.startswith("/"):
            k = parse_link(text)
            if not k:
                if chat in self.wait:
                    pins, bad = read_pins(text)
                    if pins:
                        p = E.edit(self.wait.pop(chat), pins=pins, active=True)
                        return self.say(chat, f"✅ {p['id']} is tracked at {len(p['pins'])} pincodes." + (f"\nNot understood: {html.escape(', '.join(bad))}" if bad else ""))
                return self.say(chat, HELP)
            if k["kind"] == "list":
                E.add_list(text)
                return self.say(chat, "✅ The crawl has started. Prices are saved in the first round, then every drop is sent.")
            p, new = E.add(text)
            self.wait[chat] = p["id"]
            return self.say(chat, f"{'✅ Saved' if new else 'ℹ️ Already saved'}\n📦 <b>{html.escape(p['title'])}</b>\n🆔 <code>{p['id']}</code>\n\n📍 Reply with pincodes or a city to start tracking.\nOr /where {p['id']} to see where it is available.")
        if cmd in ("/start", "/help"):
            return self.say(chat, HELP)
        if cmd in ("/list", "/product", "/products", "/active"):
            ps = [p for p in E.products("auto=0") if cmd != "/active" or p["active"]]
            return self.say(chat, "\n\n".join(f"{'🟢' if p['active'] else '⚪'} <code>{p['id']}</code> {html.escape(p['title'])}\n📍 {len(p['pins'])} pincodes · {', '.join(SHOP[x] for x in p['ways'])}" for p in ps) or "📭 Nothing here yet. Send a product link.")
        if cmd == "/crawl":
            shop = {"rd": "rd", "reliance": "rd", "jm": "jm", "jiomart": "jm"}.get(a[0].lower()) if a else None
            if not shop:
                L = E.db.all("SELECT * FROM lists ORDER BY id")
                return self.say(chat, "Usage: /crawl rd smart phones   or   /crawl jm mobiles\n\n" + "\n".join(f"{'🟢' if x['active'] else '⚪'} {SHOP[x['shop']]}: {html.escape(x['name'])} · {x['items']:,} products" for x in L[:60]))
            word = " ".join(a[1:]).lower()
            hit = [c for c in E.categories(shop) if word and word in c["name"].lower()]
            exact = [c for c in hit if c["name"].lower() == word]
            if len(exact or hit) != 1:
                return self.say(chat, ("Which one?\n" if hit else "No category has that name. Some of them:\n") + "\n".join(f"/crawl {shop} {html.escape(c['name'])}" for c in (hit or E.categories(shop))[:25]))
            c = (exact or hit)[0]
            return self.say(chat, f"✅ Crawling {html.escape(c['name'])}. Prices are saved in the first round, then every drop is sent." if E.crawl(shop, [c["url"]]) else "ℹ️ Already being crawled.")
        p = E.product(a[0]) if a else None
        if cmd not in ("/add", "/remove", "/check", "/where", "/target", "/quick", "/offers"):
            return self.say(chat, HELP)
        if not p:
            raise ValueError(f"{a[0].upper()} not found. /list shows all products." if a else f"Usage: {cmd} JM001")
        rest = " ".join(a[1:])
        if cmd == "/add":
            pins, bad = read_pins(rest.replace(" ", ",") if re.fullmatch(r"[\d ,]+", rest) else rest)
            if rest and not pins:
                raise ValueError("Not understood: " + ", ".join(bad))
            p = E.edit(p["id"], pins=pins or None, active=True)
            self.wait.pop(chat, None)
            return self.say(chat, f"✅ <b>{p['id']}</b> is being tracked\n📦 {html.escape(p['title'])}\n📍 {', '.join(p['pins'][:20])}{' …' if len(p['pins']) > 20 else ''}\n🛒 {', '.join(SHOP[x] for x in p['ways'])}")
        if cmd == "/remove":
            E.edit(p["id"], active=False)
            return self.say(chat, f"⛔ {p['id']} is no longer checked.")
        if cmd == "/target":
            v = re.sub(r"[^\d.]", "", rest)
            p = E.edit(p["id"], target=float(v or 0))
            return self.say(chat, f"🎯 {p['id']}: " + (f"alert at {inr(p['target'])} or less." if p["target"] else "target removed."))
        if cmd == "/quick":
            if p["shop"] != "jm" or rest.lower() not in ("on", "off", "only"):
                raise ValueError("Usage: /quick JM001 on | off | only (JioMart products)")
            p = E.edit(p["id"], ways={"on": ["jm", "jq"], "off": ["jm"], "only": ["jq"]}[rest.lower()])
            return self.say(chat, f"🛒 {p['id']}: {', '.join(SHOP[x] for x in p['ways'])}")
        if cmd == "/offers":
            got = E.check_offers(p)
            return self.say(chat, f"📦 <b>{html.escape(p['title'])}</b>\n\n" + ("\n".join(f"{'💳' if o['kind'] in ('bank', 'emi') else '🎟'} {html.escape(o['text'])}" + (f"\n     Blocked on card: {inr(o['blocked'])}" if o.get("blocked") else "") for o in got[:25]) or "No offers now."))
        if cmd == "/check":
            t = [f"📦 <b>{html.escape(p['title'])}</b>", f"🆔 <code>{p['id']}</code>"]
            for way in p["ways"]:
                t.append(f"\n<b>{SHOP[way]}</b>")
                for pin in p["pins"][:15]:
                    try:
                        r = E.look(way, [p], pin)[p["id"]]
                        t.append(f"{'🟢' if r and r['available'] else '🔴'} {html.escape(place_name(pin))}" + (" · no Quick store" if r is None else (f" · {inr(r['price'])}" if r["price"] else "") + (f" · {html.escape(r['delivery'])}" if r["available"] and r["delivery"] else "")))
                    except ShopError as e:
                        t.append(f"⚠️ {pin}: {html.escape(str(e))}")
            return self.say(chat, "\n".join(t))
        if cmd == "/where":
            m = re.match(r"(quick|normal)\b\s*(.*)", rest, re.I)
            ways, scope = (["jq"] if m and m.group(1).lower() == "quick" else ["jm"] if m else p["ways"]) if p["shop"] == "jm" else ["rd"], (m.group(2) if m else rest) or "all"
            ids = [E.scan(p["id"], way, scope) for way in ways]
            n = E.db.one("SELECT total FROM scans WHERE id=?", ids[0])["total"]
            self.say(chat, f"🔎 Checking {n:,} pincodes on {', '.join(SHOP[x] for x in ways)}. The result comes here when it is done.")
            for sid in ids:
                while E.db.one("SELECT status FROM scans WHERE id=?", sid)["status"] == "running":
                    time.sleep(2)
                self.say(chat, E.scan_text(sid))


# ============================================================ start
def test(link, pin):
    """python3 tracker.py test <link> [pin]"""
    k = parse_link(link)
    if not k or k["kind"] != "product":
        return print("Give a product link from jiomart.com or reliancedigital.in")
    E = Engine(":memory:")
    shop = E.rd if k["shop"] == "rd" else E.jm
    box = {}
    if k["shop"] == "rd":
        steps = [("product and price", lambda: box.setdefault("i", shop.info(k["slug"]))), (f"stock at {pin}", lambda: shop.stock(box["i"]["article"], pin))]
    else:
        steps = [("product", lambda: box.setdefault("i", shop.info(k["slug"]))), (f"place of {pin}", lambda: shop.place(pin)), ("Quick stores there", lambda: [(s["name"], s["eta"]) for s in shop.stores(shop.place(pin))]),
                 ("JioMart", lambda: shop.prices([(k["slug"], box["i"]["size"])], pin, False)), ("JioMart Quick", lambda: shop.prices([(k["slug"], box["i"]["size"])], pin, True) or "no Quick store at this pincode")]
    print("proxy:", "on" if E.clients[k["shop"]].proxy else "off", "(.env only; proxies from the dashboard are not used in this test)")
    for name, fn in steps:
        try:
            print(f"OK      {name}: {fn()}")
        except Exception as e:
            print(f"FAILED  {name}: {type(e).__name__} {e}")


def crawltest():
    """python3 tracker.py crawltest   (reads the categories and two pages of phones from both shops)"""
    E = Engine(":memory:")
    for shop, api in (("rd", E.rd), ("jm", E.jm)):
        try:
            cats = E.categories(shop)
            print(f"OK      {SHOP[shop]}: {len(cats)} categories, first: {', '.join(c['name'] for c in cats[:6])}")
            c, page, slugs = cats[0], None, set()
            for n in (1, 2):
                rows, page, total = api.listing(c["url"], page)
                slugs |= {r["slug"] for r in rows}
                print(f"{'OK     ' if rows else 'EMPTY  '} {c['name']} page {n}: {len(rows)} products, {len(slugs)} different so far, {total} in all" + (f", e.g. {rows[0]['title']} {rows[0]['price']}" if rows else ""))
                if not page:
                    break
            r = next((x for x in rows if x["code"] and is_5g(x["title"])), None)
            if not r:
                print(f"SKIPPED offers of {SHOP[shop]}: no 5G phone on this page")
            else:
                got = api.offers(r["slug"], r["code"], r["price"], r["cat"], r["brand"])
                print(f"OK      offers of {r['title']}: {len(got)}")
                for o in got[:6]:
                    print("          ", o["kind"], "|", o["text"], "|", o["amount"] or "", "| blocked " + str(o["blocked"]) if o.get("blocked") else "")
        except Exception as e:
            print(f"FAILED  {SHOP[shop]}: {type(e).__name__} {e}")


def main(phones=None):
    E = Engine()
    if not E.db.one("SELECT 1 FROM settings WHERE k='details_v1'"):      # once: everything crawled before brands and categories were saved is read again now
        E.db.run("UPDATE lists SET checked=1 WHERE checked>1")
        E.db.run("INSERT INTO settings VALUES('details_v1','1')")
    if phones:
        pins, bad = read_pins(phones.replace(" ", ","))
        if bad or not 1 <= len(pins) <= 10:
            return print(f"Give 1 to 10 pincodes, separated by commas (understood: {len(pins)}" + (f", not understood: {', '.join(bad)}" if bad else "") + ").")
        for k, v in (("rps_rd", 200), ("rps_jm", 200), ("workers", 200)):
            E.set(k, v)
        print("Reading the phone categories ...")
        E.phones_on(pins)
    elif E.phones:                                            # reads the category list again, so an update can correct the crawl
        threading.Thread(target=E.phones_on, args=(E.phones,), daemon=True).start()
    log(f"Jio Radar started | products {len(E.products())} | places {len(LOCATIONS):,} | proxy RD {'on' if E.clients['rd'].proxy else 'off'}, JioMart {'on' if E.clients['jm'].proxy else 'off'}")
    for w in ("rd", "jm"):
        if not all(tg_target(w)[:2]):
            log(f"[telegram] {SHOP[w]}: no bot token / chat id in .env, alerts stay on the dashboard")
    for t, a in ((E.loop, ("rd",)), (E.loop, ("jm",)), *((E.list_loop, (w, i)) for w in ("rd", "jm") for i in range(20)), (E.offer_loop, ("rd",)), (E.offer_loop, ("jm",)), (E.send_loop, ())):
        threading.Thread(target=t, args=a, daemon=True).start()
    for token in {tg_target("rd")[0], tg_target("jm")[0], tg_target("jq")[0]} - {""}:
        Bot(E, token).start()
    import dashboard
    dashboard.serve(E)


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "test":
        test(sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else "110025")
    elif len(sys.argv) > 2 and sys.argv[1] == "phones":
        main(" ".join(sys.argv[2:]))
    elif sys.argv[1:] == ["export"]:
        _E = Engine()
        for _path, _n in _E.export():
            print(f"{_n:,} products  {_path}")
        for _note in _E.export_note:
            print("NOTE ", _note)
    elif sys.argv[1:] == ["crawltest"]:
        crawltest()
    else:
        main()
