"""-backend-list, -install, -remove and -pin in Python, and the install a
-backend run needs, so that python -m manyan needs neither curl nor tar. The
reference is manyan.c's section on backends (docs/backends.md): the files,
messages and statuses are its, byte for byte.

A str here holds bytes, one a character (Latin-1), as C's strings do."""
import base64
import errno
import hashlib
import http.client
import json
import os
import platform
import re
import secrets
import shutil
import signal
import ssl
import stat
import string
import sys
import tarfile
import urllib.parse

RELEASES = "https://github.com/soasme/tlaplus-mc-standalone/releases/download"
INDEX = "https://github.com/soasme/tlaplus-mc-standalone/releases/latest/download/index.json"
USAGE = ("usage: manyan -backend NAME[@VERSION] [OPTIONS] SPEC | -backend-list [-all] | "
         "-backend-install NAME[@VERSION] | -backend-remove NAME[@VERSION] | -backend-pin NAME[@VERSION]")
ERROR = 255


class Die(Exception):
    def __init__(self, message, of="manyan"):
        super().__init__(message)
        self.of = of


def _path(s):
    return s.encode("latin-1")


def _err(line):
    sys.stdout.flush()
    sys.stderr.buffer.write(_path(line) + b"\n")
    sys.stderr.flush()


def _out(line):
    sys.stdout.buffer.write(_path(line) + b"\n")
    sys.stdout.flush()


def _native(s):
    """s as Python names a file, for tarfile, which takes no bytes."""
    return os.fsdecode(_path(s))


def _bytes(name):
    """A name of Python's as a str of its bytes."""
    return os.fsencode(name).decode("latin-1")


def _tar(path, **options):
    return tarfile.open(_path(path), "r:gz", encoding=sys.getfilesystemencoding(), errors="surrogateescape", **options)


def _env(name):
    return os.environ.get(name, "").encode(sys.getfilesystemencoding(), "surrogateescape").decode("latin-1")


def _read(path):
    """path's bytes, or None where it cannot be read."""
    try:
        with open(_path(path), "rb") as f:
            return f.read().decode("latin-1")
    except OSError:
        return None


# -- JSON, as manyan.c reads and writes it: duplicate keys and numbers stay.

MISSING = object()


class Obj(list):
    """An object: [key, value] pairs, in order."""

    def get(self, key):
        return next((v for k, v in self if k == key), MISSING)

    def set(self, key, value):
        for pair in self:
            if pair[0] == key:
                pair[1] = value
                return
        self.append([key, value])


class Num(str):
    """A number, as written."""

    def value(self):
        s = self.lower()
        if "x" in s:
            return float.fromhex(s)
        return float(s.split("(")[0])


_NUMBER = re.compile(r"[+-]?(inf(inity)?|nan(\([0-9a-z_]*\))?|0x([0-9a-f]+(\.[0-9a-f]*)?|\.[0-9a-f]+)(p[+-]?\d+)?"
                     r"|(\d+(\.\d*)?|\.\d+)(e[+-]?\d+)?)", re.I | re.A)


def _get(j, key):
    return j.get(key) if isinstance(j, Obj) else MISSING


def _str(j, key):
    v = _get(j, key)
    return v if type(v) is str else None


class _Bad(Exception):
    pass


def _value(s, i, depth):
    def skip(i, more=""):
        while i < len(s) and s[i] in " \t\r\n" + more:
            i += 1
        return i

    i = skip(i)
    if depth > 64 or i >= len(s):
        raise _Bad
    c = s[i]
    if c in "{[":
        j = Obj() if c == "{" else []
        i += 1
        while True:
            i = skip(i, ",")
            if s[i:i + 1] == ("}" if c == "{" else "]"):
                return j, i + 1
            if c == "{":
                key, i = _value(s, i, depth + 1)
                i = skip(i)
                if type(key) is not str or s[i:i + 1] != ":":
                    raise _Bad
                i += 1
            v, i = _value(s, i, depth + 1)
            j.append([key, v] if c == "{" else v)
    if c == '"':
        out = []
        i += 1
        while True:
            if i >= len(s):
                raise _Bad
            e = s[i]
            if e == '"':
                return "".join(out), i + 1
            if e == "\\":
                i += 1
                e = s[i:i + 1]
                if not e:
                    raise _Bad
                if e == "u":
                    def hex4(at):
                        h = s[at:at + 4]
                        return int(h, 16) if re.fullmatch("[0-9a-fA-F]{4}", h) else -1
                    u = hex4(i + 1)
                    if u < 0:
                        raise _Bad
                    i += 4
                    low = hex4(i + 3) if 0xd800 <= u < 0xdc00 and s[i + 1:i + 3] == "\\u" else -1
                    if 0xdc00 <= low < 0xe000:
                        u, i = 0x10000 + ((u - 0xd800) << 10) + (low - 0xdc00), i + 6
                    out.append(chr(u).encode("utf-8", "surrogatepass").decode("latin-1"))
                    i += 1
                    continue
                e = {"b": "\b", "f": "\f", "n": "\n", "r": "\r", "t": "\t"}.get(e, e)
            out.append(e)
            i += 1
    for word, v in (("true", True), ("false", False), ("null", None)):
        if s.startswith(word, i):
            return v, i + len(word)
    m = _NUMBER.match(s, i)
    if not m:
        raise _Bad
    return Num(m.group()), m.end()


def _parse(text):
    """The value text begins with and where it ends, or (MISSING, 0)."""
    if text is None:
        return MISSING, 0
    try:
        return _value(text.split("\0")[0], 0, 0)
    except _Bad:
        return MISSING, 0


def _quote(s):
    short = {"\b": "\\b", "\t": "\\t", "\n": "\\n", "\f": "\\f", "\r": "\\r", '"': '\\"', "\\": "\\\\"}
    return '"%s"' % "".join(short.get(c) or ("\\u%04x" % ord(c) if c < " " else c) for c in s)


def _compact(j):
    if j is None or j is True or j is False:
        return {None: "null", True: "true", False: "false"}[j]
    if isinstance(j, Num):
        return str(j)
    if isinstance(j, str):
        return _quote(j)
    if isinstance(j, Obj):
        return "{%s}" % ",".join(f"{_quote(k)}:{_compact(v)}" for k, v in j)
    return "[%s]" % ",".join(map(_compact, j))


def _write(j, depth=0):
    """j as tlasm writes it."""
    flat = type(j) is list and not any(isinstance(v, list) for v in j)
    if not isinstance(j, list) or not j or flat:
        return _compact(j)
    pad = " " * (2 * depth + 2)
    if isinstance(j, Obj):
        items = [f"{pad}{_quote(k)}: {_write(v, depth + 1)}" for k, v in j]
    else:
        items = [pad + _write(v, depth + 1) for v in j]
    opening, closing = "{}" if isinstance(j, Obj) else "[]"
    return opening + "\n" + ",\n".join(items) + "\n" + " " * (2 * depth) + closing


def _save(path, text):
    """path written whole or not at all, a symlink written through."""
    cannot = Die(f"cannot write {path}", "tlasm")
    try:
        if os.path.islink(_path(path)):
            path = os.path.realpath(_path(path)).decode("latin-1")
    except OSError:
        pass
    tmp = f"{path}.tmp{os.getpid()}"
    try:
        with open(_path(tmp), "wb") as f:
            try:
                os.fchmod(f.fileno(), stat.S_IMODE(os.stat(_path(path)).st_mode))
            except FileNotFoundError:
                pass
            f.write(_path(text))
        os.replace(_path(tmp), _path(path))
    except OSError:
        try:
            os.remove(_path(tmp))
        except OSError:
            pass
        raise cannot


# -- The cache.

def _target():
    system = {"Darwin": "macos", "Linux": "linux"}.get(platform.system())
    machine = {"arm64": "arm64", "aarch64": "arm64", "x86_64": "x86_64"}.get(platform.machine())
    if not system or not machine:
        raise Die("there are no prebuilt checkers for this system")
    return f"{system}-{machine}"


def _word(s):
    return bool(re.fullmatch(r"[A-Za-z0-9_+][A-Za-z0-9._+-]*", s))


def _sha(s):
    return bool(re.fullmatch("[0-9a-f]{64}", s))


def _dir():
    home, xdg, h = _env("MANYAN_HOME"), _env("XDG_DATA_HOME"), _env("HOME")
    if home:
        d = f"{home}/backends"
    elif xdg:
        d = f"{xdg}/manyan/backends"
    elif h:
        d = h + ("/Library/Application Support" if sys.platform == "darwin" else "/.local/share") + "/manyan/backends"
    else:
        raise Die("set MANYAN_HOME: there is no home directory")
    return d if d.startswith("/") else f"./{d}"


def _remove_tree(path):
    """path's tree removed, made writable first (a checker's may not be); whether it went."""
    def writable(p):
        try:
            mode = os.lstat(p).st_mode
            if not stat.S_ISLNK(mode):
                os.chmod(p, stat.S_IMODE(mode) | stat.S_IRUSR | stat.S_IWUSR | (stat.S_IXUSR if stat.S_ISDIR(mode) else 0))
        except OSError:
            pass

    def walk(p):
        writable(p)
        try:
            if stat.S_ISDIR(os.lstat(p).st_mode):
                for name in os.listdir(p):
                    walk(os.path.join(p, name))
        except OSError:
            pass

    p = _path(path)
    walk(p)
    if os.path.isdir(p) and not os.path.islink(p):
        shutil.rmtree(p, ignore_errors=True)
    elif os.path.lexists(p):
        os.remove(p)
    return not os.path.lexists(p)


class _Scratch:
    """The scratch directories, removed at the end, or a signal's."""

    def __init__(self):
        self.made, self.was, self.read = [], {}, None

    def _sweep(self):
        for d in self.made:
            _remove_tree(d)
        self.made.clear()

    def _signal(self, number, frame):
        self._sweep()
        signal.signal(number, signal.SIG_DFL)
        os.kill(os.getpid(), number)

    def make(self, where):
        if not self.was:
            for number in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
                if signal.getsignal(number) != signal.SIG_IGN:
                    self.was[number] = signal.signal(number, self._signal)
        while True:   # mkdtemp(3)'s names, as manyan's
            d = f"{where}/.tmp-" + "".join(secrets.choice(string.ascii_letters + string.digits) for _ in range(6))
            try:
                os.mkdir(_path(d), 0o700)
                break
            except FileExistsError:
                pass
            except OSError:
                raise Die(f"cannot make a directory in {where}")
        self.made.append(d)
        return d

    def read_dir(self):
        """Where what is read of the releases goes."""
        self.read = self.read or self.make(_env("TMPDIR") or "/tmp")
        return self.read

    def close(self):
        self._sweep()
        for number, was in self.was.items():
            signal.signal(number, was)
        self.was, self.read = {}, None


# -- Downloads.

def _bypassed(host):
    names = _env("no_proxy") or _env("NO_PROXY")
    for name in (n.strip().lstrip(".").lower() for n in names.split(",")):
        if name == "*" or name and (host == name or host.endswith("." + name)):
            return True
    return False


def _basic(url):
    pair = f"{urllib.parse.unquote(url.username or '')}:{urllib.parse.unquote(url.password or '')}"
    return "Basic " + base64.b64encode(pair.encode()).decode()


def _get_https(url, f):
    ca = os.environ.get("CURL_CA_BUNDLE") or os.environ.get("SSL_CERT_FILE")
    context = ssl.create_default_context(cafile=ca or None)
    # python.org's macOS builds have no roots until the user installs some; curl uses the system's
    if not ca and sys.platform == "darwin" and not context.cert_store_stats()["x509_ca"] and os.path.exists("/etc/ssl/cert.pem"):
        context.load_verify_locations("/etc/ssl/cert.pem")
    for _ in range(51):
        at = urllib.parse.urlsplit(url)
        if at.scheme.lower() != "https" or not at.hostname:
            raise OSError("not https")
        proxy = _env("https_proxy") or _env("HTTPS_PROXY") or _env("all_proxy") or _env("ALL_PROXY")
        headers = {"User-Agent": "manyan", "Accept": "*/*"}
        if at.username is not None:
            headers["Authorization"] = _basic(at)
        if proxy and not _bypassed(at.hostname.lower()):
            p = urllib.parse.urlsplit(proxy if "://" in proxy else "http://" + proxy)
            if p.scheme.lower() != "http":
                raise OSError("unsupported proxy")
            connection = http.client.HTTPSConnection(p.hostname, p.port or 1080, timeout=300, context=context)
            connection.set_tunnel(at.hostname, at.port or 443,
                                  {"Proxy-Authorization": _basic(p)} if p.username is not None else {})
        else:
            connection = http.client.HTTPSConnection(at.hostname, at.port or 443, timeout=300, context=context)
        try:
            path = urllib.parse.quote_from_bytes(_path(at.path or "/"), safe="/%:@!$&'()*+,;=-._~[]")
            connection.request("GET", path + ("?" + at.query if at.query else ""), headers=headers)
            response = connection.getresponse()
            where = response.getheader("Location")
            if response.status in (301, 302, 303, 307, 308) and where:
                url = urllib.parse.urljoin(url, where)
                continue
            if response.status >= 400:
                raise OSError("status")
            shutil.copyfileobj(response, f, 1 << 16)
            if response.length:
                raise OSError("short")
            return
        finally:
            connection.close()
    raise OSError("too many redirects")


def _try_fetch(url, file, local):
    """url's content in file; whether it was had."""
    if not (url.startswith("https://") or local and url.startswith("file://")):
        raise Die(f"{url} is not an https:// URL")
    try:
        with open(_path(file), "wb") as f:
            if url.startswith("https://"):
                _get_https(url, f)
            else:
                host, slash, path = url[7:].partition("/")
                if host not in ("", "localhost", "127.0.0.1"):
                    return False
                with open(urllib.parse.unquote_to_bytes(_path(slash + path)), "rb") as source:
                    shutil.copyfileobj(source, f, 1 << 16)
    except (OSError, ValueError, http.client.HTTPException):
        return False
    return True


def _fetch(url, file, local):
    if not _try_fetch(url, file, local):
        raise Die(f"cannot download {url}")


# -- The index, what is installed, and the pin.

class Checker:
    def __init__(self, name, version, release, sha, where):
        self.name, self.version, self.release, self.sha, self.where = name, version, release, sha, where


class Index(list):
    """The target's checkers of a release."""
    release, local, entries = None, False, ()


def _index_url(release):
    if release:
        return f"{_env('MANYAN_BACKENDS_RELEASES') or RELEASES}/{release}/index.json"
    return _env("MANYAN_BACKENDS_INDEX") or INDEX


def _index(scratch, release, need=True):
    url = _index_url(release)
    file = scratch.read_dir() + "/index.json"
    out = Index()
    out.local = url.startswith("file://")
    if need:
        _fetch(url, file, out.local)
    elif not _try_fetch(url, file, out.local):
        return out
    j = _parse(_read(file))[0]
    entries = _get(j, "artifacts")
    if type(entries) is not list or _str(j, "release") is None:
        raise Die(f"{url} is not a release index")
    out.release, out.entries = _str(j, "release"), entries
    if not _word(out.release):
        raise Die(f"{url} has a bad release")  # written into installed.json and a pin
    for e in entries:
        c, v, t, u, s = (_str(e, k) for k in ("checker", "version", "target", "url", "sha256"))
        if None in (c, v, t, u, s):
            raise Die(f"{url} has an entry with no checker, version, target, url or sha256")
        if t != _target():
            continue
        if not (_word(c) and _word(v) and _sha(s)):
            raise Die(f"{url} has a bad entry for {c}")
        out.append(Checker(c, v, out.release, s, u))
    return out


def _find(checkers, name, version):
    return next((c for c in checkers if c.name == name and version in (None, c.version)), None)


def _triple(s):
    v = [0, 0, 0]
    s = s[1:] if s.startswith("v") else s
    for i in range(3):
        m = re.match("[0-9]+", s)
        if not m or len(m.group()) > 18:
            break
        v[i], s = int(m.group()), s[m.end():]
        if not s.startswith("."):
            break
        s = s[1:]
    return v


def _installed(name=None):
    """The installed checkers, the one released last first; name's only, if given."""
    top, target = _dir(), _target()

    def entries(d):
        try:
            with os.scandir(_path(d)) as found:
                return [e.name.decode("latin-1") for e in found]
        except OSError:
            return []

    out = []
    for checker in entries(top):
        if checker.startswith(".") or name and checker != name:
            continue
        for e in entries(f"{top}/{checker}"):
            if len(e) <= len(target) + 1 or not e.endswith(f"-{target}"):
                continue
            where = f"{top}/{checker}/{e}"
            j = _parse(_read(f"{where}/installed.json"))[0]
            fields = [_str(j, k) for k in ("checker", "version", "release", "sha256")]
            if None in fields or fields[0] != checker:
                continue
            out.append(Checker(*fields, where))
    return sorted(out, key=lambda c: _triple(c.release), reverse=True)


def _check_entries(archive, name):
    try:
        with _tar(archive) as t:
            names = [_bytes(m.name) + ("/" if m.isdir() else "") for m in t.getmembers()]
    except Exception:
        raise Die(f"cannot read the archive of {name}")
    for line in names:
        if not (line == name or line.startswith(name + "/")) or ".." in line.split("/"):
            raise Die(f"the archive of {name} has {line} outside of {name}/; nothing installed")


def _follow(root, at, target, left):
    """Where target leads from at, a list of the names under root, links on the
    way followed, left[0] of them at most; None where that leaves root. What does
    not exist is followed by name (manyan.c's bk_follow)."""
    if target.startswith("/"):
        return None
    for name in target.split("/"):
        if name in ("", "."):
            continue
        if name == "..":
            if not at:
                return None
            at = at[:-1]
            continue
        try:
            to = os.readlink(os.path.join(root, *at, name))
        except OSError:
            at = at + [name]
            continue
        left[0] -= 1
        at = _follow(root, at, to, left) if left[0] else None
        if at is None:
            return None
    return at


def _safe(root, under=()):
    """Whether what was unpacked is directories, files and links that lead to
    somewhere under root."""
    for name in os.listdir(os.path.join(root, *under)):
        path = os.path.join(root, *under, name)
        mode = os.lstat(path).st_mode
        if stat.S_ISDIR(mode):
            ok = _safe(root, (*under, name))
        elif stat.S_ISLNK(mode):
            ok = _follow(root, list(under), os.readlink(path), [40]) is not None
        else:
            ok = stat.S_ISREG(mode)
        if not ok:
            return False
    return True


def _unpack(archive, x):
    """archive's tree in the new directory x, nothing written outside it."""
    root = os.path.realpath(_native(x))

    def plain(name):
        """name under root, reached through no symlink."""
        path = os.path.join(root, os.path.normpath(name))
        if os.path.commonpath([root, path]) != root or os.path.realpath(path) != path:
            raise OSError("outside, or through a symlink")
        return path

    def checked(members):
        for m in members:
            plain(m.name)
            if m.islnk():
                plain(m.linkname)
            elif not (m.issym() or m.isreg() or m.isdir()):
                raise OSError("a device or FIFO")
            yield m

    options = {}
    if hasattr(tarfile, "data_filter"):   # its checks, but a link is kept as written
        options["filter"] = lambda m, dest: tarfile.data_filter(m, dest).replace(linkname=m.linkname, deep=False)
    with _tar(archive, errorlevel=2) as t:
        t.extractall(root, members=checked(t), **options)
    if not _safe(root):
        raise OSError("a link outside")


def _have(c):
    return next((h for h in _installed(c.name) if (h.version, h.sha) == (c.version, c.sha)), None)


def _install(scratch, index, c):
    """c of the index, downloaded, checked and installed (or already there)."""
    target = _target()
    where = f"{_dir()}/{c.name}/{c.version}-{target}"
    have = _have(c)
    if have:
        return have
    _err(f"manyan: installing {c.name} {c.version} for {target}")

    def mkdirs(path):
        try:
            os.makedirs(_path(path), exist_ok=True)
        except OSError:
            raise Die(f"cannot make {path}")

    mkdirs(_dir())
    tmp = scratch.make(_dir())
    archive = f"{tmp}/archive.tar.gz"
    _fetch(c.where, archive, index.local)
    digest = hashlib.sha256()
    with open(_path(archive), "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            digest.update(chunk)
    if digest.hexdigest() != c.sha:
        raise Die(f"{c.where} has SHA-256 {digest.hexdigest()}, not the index's {c.sha}; nothing installed")
    _check_entries(archive, c.name)
    x = f"{tmp}/x"
    mkdirs(x)
    try:
        _unpack(archive, x)
    except Exception:
        raise Die(f"cannot unpack {archive}")
    if not os.access(_path(f"{x}/{c.name}/bin/{c.name}"), os.X_OK):
        raise Die(f"the archive of {c.name} has no bin/{c.name}; nothing installed")
    _save(f"{x}/installed.json", '{"checker": "%s", "version": "%s", "target": "%s", "release": "%s", "sha256": "%s"}\n'
          % (c.name, c.version, target, index.release, c.sha))
    mkdirs(f"{_dir()}/{c.name}")
    tried = False
    while True:
        try:
            os.rename(_path(x), _path(where))
            break
        except OSError as e:
            have = _have(c)   # an install of the same made meanwhile
            if have:
                return have
            if tried or e.errno not in (errno.EEXIST, errno.ENOTEMPTY):
                raise Die(f"cannot move the install to {where}: {e.strerror}")
            if not _remove_tree(where):
                raise Die(f"cannot remove {where}, which is not this install")
            tried = True
    return Checker(c.name, c.version, index.release, c.sha, where)


def _root(start):
    """The directory at or above start with a tlasm.json, as a relative path, or None."""
    p = start
    while True:
        if os.path.exists(_path(p + "tlasm.json")):
            return p
        try:
            here, up = os.stat(_path(p + ".")), os.stat(_path(p + ".."))
        except OSError:
            return None
        if (here.st_dev, here.st_ino) == (up.st_dev, up.st_ino):
            return None
        p += "../"


def _read_manifest(path):
    try:
        with open(_path(path), "rb") as f:
            return f.read().decode("latin-1")
    except FileNotFoundError:
        return None
    except OSError as e:
        raise Die(f"{path}: cannot read it: {e.strerror}", "tlasm")


def _not_json(constant):
    raise ValueError(constant)


def _manifest(text, path):
    # As tl_parse: RFC 8259, no more than _parse reads, up to a NUL (#349).
    if text.startswith("\xef\xbb\xbf"):
        raise Die(f"{path} starts with a byte order mark", "tlasm")
    text = text.split("\0")[0]
    j, _ = _parse(text)   # MISSING past its depth
    try:
        json.loads(text, parse_int=str, parse_float=str, parse_constant=_not_json)
    except (ValueError, RecursionError):
        j = MISSING
    if j is MISSING:
        raise Die(f"{path} is not valid JSON", "tlasm")
    if not isinstance(j, Obj):
        raise Die(f"{path} is not a JSON object", "tlasm")
    v = j.get("tlasm")
    if not isinstance(v, Num) or v.value() < 1:
        raise Die(f'{path} has no "tlasm": 1', "tlasm")
    if v.value() != 1:
        raise Die(f"{path} is of tlasm {'%g' % v.value()}, newer than this manyan's 1", "tlasm")
    return j


def _pin(start, name):
    """The pinned version of name, its release and this system's hash."""
    root = None if start is None else _root(start)
    path = None if root is None else root + "tlasm.json"
    text = None if path is None else _read_manifest(path)
    if text is None:
        return None, None, None
    backends = _manifest(text, path).get("backends")
    if backends is not MISSING and not isinstance(backends, Obj):
        raise Die(f'{path}: "backends" is not an object', "tlasm")
    p = _get(backends, name)
    if type(p) is str:
        return p, None, None
    if isinstance(p, Obj):
        return _str(p, "version"), _str(p, "release"), _str(p.get("sha256"), _target())
    if p is not MISSING:
        raise Die(f"{path}: backends.{name} is neither a version nor an object", "tlasm")
    return None, None, None


def _release_of(scratch, name, version, sha):
    """(the release that had name's version by versions.json, the URL of one unread)."""
    index = _index_url(None)
    if "/" not in index:
        return None, None
    url = index[:index.rindex("/") + 1] + "versions.json"
    file = scratch.read_dir() + "/versions.json"
    j = _parse(_read(file))[0] if _try_fetch(url, file, url.startswith("file://")) else MISSING
    checkers = _get(j, "checkers")
    if not isinstance(checkers, Obj):
        return None, url
    found = _get(checkers.get(name), version)
    for e in found if type(found) is list else ():   # newest first
        r, h = _str(e, "release"), _str(_get(e, "sha256"), _target())
        if r is not None and _word(r) and h is not None and sha in (None, h):
            return r, None
    return None, None


def _locate(scratch, name, version, release, sha):
    """name's version (None: the latest) and the index it is of."""
    index = _index(scratch, release)
    c = _find(index, name, version)
    had, unread = (None, None) if c or not version or release else _release_of(scratch, name, version, sha)
    if had:
        old = _index(scratch, had)
        c = _find(old, name, version)
        if c:
            return c, old
    if c:
        return c, index
    message = (f"no {name}{' ' + version if version else ''} for {_target()} in release {index.release}; it has:"
               + "".join(f" {i.name}@{i.version}" for i in index))
    other = _find(index, name, None)
    if other:
        message += f"\nmanyan: to pin one: manyan -backend-pin {name}@{other.version}"
    if unread:
        message += f"\nmanyan: an older release may have it, but cannot read {unread}"
    raise Die(message)


def _resolve(scratch, start, name, version, warn):
    """(checker, whether it was installed here) of NAME[@VERSION]: the version
    given, else the pin's, else the newest installed, else the index's."""
    pinned, release, sha = _pin(start, name)
    version = version or pinned
    if not pinned or pinned != version:
        release = sha = None
    if release is not None and not _word(release):
        raise Die(f"not a release: {release}")
    warning = None
    if pinned and pinned == version and (release is None or sha is None):
        warning = (f"manyan: {name} {version} pin has no {'hash for ' if release is not None else 'release'}"
                   f"{_target() if release is not None else ''}; run `manyan -backend-pin {name}@{version}` to complete it")
    if warn and warning:   # before anything else, as manyan's
        _err(warning)
        os.environ["MANYAN_BACKENDS_WARNED"] = "1"   # so that the run does not say it again
    for have in _installed(name):
        if version and have.version != version:
            continue
        if sha is not None and have.sha != sha:
            raise Die(f"{name} {version} is installed with SHA-256 {have.sha}, not the pin's {sha}; "
                      f"run -backend-remove {name}@{version}")
        return have, False
    c, index = _locate(scratch, name, version, release, sha)
    if sha is not None and c.sha != sha:
        raise Die(f"{name} {version} has SHA-256 {c.sha} in release {index.release}, not the pin's {sha}; nothing installed")
    return _install(scratch, index, c), True


def _pin_write(scratch, name, version):
    root = _root("") or ""
    path = root + "tlasm.json"
    text = _read_manifest(path)
    c = _resolve(scratch, root if version else None, name, version, False)[0]
    m = _manifest(text, path) if text is not None else Obj([["tlasm", Num("1")]])
    backends = m.get("backends")
    if backends is MISSING:
        backends = Obj()
        m.set("backends", backends)
    if not isinstance(backends, Obj):
        raise Die(f'{path}: "backends" is not an object', "tlasm")
    old = backends.get(name)
    ov = _str(old, "version")
    orel = _str(old, "release") if ov is not None else None
    hashes = Obj()
    if ov == c.version and orel in (None, c.release):   # of this archive
        kept = _get(old, "sha256")
        for key, value in kept if isinstance(kept, Obj) else ():
            if type(value) is str:
                hashes.set(key, value)
    index = _index(scratch, None, False)
    if index.release is None or index.release != c.release:
        index = _index(scratch, c.release, False)
    if index.release is None:
        _err(f"manyan: cannot read the index of release {c.release}: only {_target()}'s hash is pinned")
    for e in index.entries if index.release is not None else ():
        n, v, t, digest = (_str(e, k) for k in ("checker", "version", "target", "sha256"))
        if n != name or v != c.version or not _word(t) or not _sha(digest):
            continue
        was = c.sha if t == _target() else _str(hashes, t)
        if was is not None and was != digest:
            raise Die(f"{name} {c.version} for {t} has SHA-256 {digest} in release {c.release}, not {was}; "
                      f"{path} is left as it was")
        hashes.set(t, digest)
    hashes.set(_target(), c.sha)
    backends.set(name, Obj([["version", c.version], ["release", c.release], ["sha256", hashes]]))
    _save(path, _write(m) + "\n")
    _out(f"{path}: {name} {c.version}")


def _command(scratch, args):
    verb = args[0][len("-backend"):]
    name, at, version = (args[1] if len(args) > 1 else "").partition("@")
    version = version if at else None
    if not verb:   # a run: install what it needs; manyan says what is wrong with it
        if len(args) >= 3 and _word(name) and (version is None or _word(version)):
            spec = args[-1]
            _resolve(scratch, spec[:spec.rfind("/") + 1], name, version, True)
        return None
    if verb == "-list" and (len(args) == 1 or args[1:] == ["-all"]):
        if len(args) == 2:
            for c in _index(scratch, None):
                _out(f"{c.name} {c.version}{' (installed)' if any(h.version == c.version for h in _installed(c.name)) else ''}")
        else:
            for c in _installed():
                _out(f"{c.name} {c.version} {_target()} release {c.release}")
        return 0
    if len(args) == 2 and _word(name) and (version is None or _word(version)):
        if verb == "-install":
            c, index = _locate(scratch, name, version, None, None)
            c = _install(scratch, index, c)
            _out(f"{c.name} {c.version}: {c.where}")
            return 0
        if verb == "-remove":
            where = f"{_dir()}/{name}/{version}-{_target()}" if version else f"{_dir()}/{name}"
            if not os.path.exists(_path(where)):
                raise Die(f"{name}{' ' + version if version else ''} is not installed")
            # out of place whole first, as an install comes: a removal stopped part-way leaves none
            gone = scratch.make(_dir())
            try:
                os.chmod(_path(where), stat.S_IMODE(os.stat(_path(where)).st_mode) | stat.S_IRWXU)
            except OSError:
                pass
            try:
                os.rename(_path(where), _path(f"{gone}/old"))
            except OSError:
                raise Die(f"cannot remove {where}")
            if not _remove_tree(gone):
                raise Die(f"cannot remove {where}")
            return 0
        if verb == "-pin":
            _pin_write(scratch, name, version)
            return 0
    _err(USAGE)
    return ERROR


def command(argv):
    """The exit status of the -backend command line argv, or None where the
    manyan executable is to go on with it: a run, what it needs installed."""
    args = [os.fsencode(a).decode("latin-1") for a in argv]
    scratch = _Scratch()
    try:
        return _command(scratch, args)
    except Die as e:
        _err(f"{e.of}: {e}")
        return ERROR
    finally:
        scratch.close()
