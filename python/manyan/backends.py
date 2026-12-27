"""python -m manyan -backend-install NAME[@VERSION] (docs/backends.md), with no
curl or tar: a checker of soasme/tlaplus-mc-standalone into the directory the
manyan program keeps them in and runs them from.

It follows manyan.c's bk_* functions, whose messages and files it writes:
change the two together. A download is kept only after its SHA-256 matched the
index's, and an install is a directory renamed into place whole."""
import errno
import hashlib
import http.client
import json
import os
import platform
import re
import shutil
import signal
import stat
import sys
import tarfile
import tempfile
import urllib.request
import zlib

INDEX = "https://github.com/soasme/tlaplus-mc-standalone/releases/latest/download/index.json"


class Error(Exception):
    pass


class Signalled(BaseException):
    """A signal that ends the command, once its scratch directories are gone."""


def signalled(signum, frame):
    raise Signalled(signum)


def die(message):
    raise Error("manyan: " + message)


def target():
    system = {"darwin": "macos", "linux": "linux"}.get(sys.platform)
    machine = {"arm64": "arm64", "aarch64": "arm64", "x86_64": "x86_64", "amd64": "x86_64"}.get(platform.machine().lower())
    if not system or not machine:
        die("there are no prebuilt checkers for this system")
    return f"{system}-{machine}"


def word(s):
    """Whether s is safe as a path component: a checker's name or a version."""
    return re.fullmatch(r"[A-Za-z0-9_+][A-Za-z0-9._+-]*", s) is not None


def backends_dir():
    home, xdg, user = os.environ.get("MANYAN_HOME"), os.environ.get("XDG_DATA_HOME"), os.environ.get("HOME")
    if home:
        return os.path.join(home, "backends")
    if xdg:
        return os.path.join(xdg, "manyan", "backends")
    if user:
        data = "Library/Application Support" if sys.platform == "darwin" else ".local/share"
        return os.path.join(user, data, "manyan", "backends")
    die("set MANYAN_HOME: there is no home directory")


class Redirects(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not newurl.startswith("https://"):
            raise OSError(f"redirected to {newurl}, which is not an https:// URL")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def fetch(url, path, local):
    """url's content in the file path. Only https; file:// too where the index
    came from one."""
    if not url.startswith("https://") and not (local and url.startswith("file://")):
        die(f"{url} is not an https:// URL")
    try:
        with urllib.request.build_opener(Redirects).open(url, timeout=300) as reply, open(path, "wb") as out:
            shutil.copyfileobj(reply, out)
            left = getattr(reply, "length", 0)
        if left:
            raise OSError("the download is cut short")
    except (OSError, ValueError, http.client.HTTPException) as e:
        print(e, file=sys.stderr)
        die(f"cannot download {url}")


def index(scratch):
    """The latest release's index: its release, the target's checkers, and
    whether it was read from a file."""
    url = os.environ.get("MANYAN_BACKENDS_INDEX") or INDEX
    path = os.path.join(scratch, "index.json")
    local = url.startswith("file://")
    fetch(url, path, local)
    try:
        with open(path, "rb") as f:
            j = json.load(f)
        artifacts, release = j["artifacts"], j["release"]
        if not isinstance(artifacts, list) or not isinstance(release, str):
            raise ValueError
    except (ValueError, KeyError, TypeError, RecursionError):
        die(f"{url} is not a release index")
    if not word(release):
        die(f"{url} has a bad release")
    checkers = []
    for e in artifacts:
        values = [e.get(k) if isinstance(e, dict) else None for k in ("checker", "version", "target", "url", "sha256")]
        if not all(isinstance(v, str) for v in values):
            die(f"{url} has an entry with no checker, version, target, url or sha256")
        name, version, system, where, sha = values
        if system != target():
            continue
        if not word(name) or not word(version) or not re.fullmatch(r"[0-9a-f]{64}", sha):
            die(f"{url} has a bad entry for {name}")
        checkers.append((name, version, where, sha))
    return release, checkers, local


def installed(where, name, version, sha):
    """Whether this very archive is installed at where."""
    try:
        with open(os.path.join(where, "installed.json"), "rb") as f:
            j = json.load(f)
        return (j["checker"], j["version"], j["sha256"]) == (name, version, sha) and isinstance(j["release"], str)
    except (OSError, ValueError, KeyError, TypeError):
        return False


def remove_tree(path):
    """path's tree removed, made writable first (a checker's may not be)."""
    for top, dirs, _ in os.walk(path):
        for d in [top] + [os.path.join(top, d) for d in dirs]:
            if not os.path.islink(d):
                try:
                    os.chmod(d, stat.S_IMODE(os.stat(d).st_mode) | 0o700)
                except OSError:
                    pass
    shutil.rmtree(path, ignore_errors=True)
    return not os.path.lexists(path)


def stays_inside(parts, links, left):
    """Whether the path of parts, following the symbolic links among links,
    stays under the root; its components if so, else None."""
    at = []
    for part in parts:
        if part in ("", "."):
            continue
        if part == "..":
            if not at:
                return None
            at.pop()
            continue
        at.append(part)
        to = links.get("/".join(at))
        if to is not None:
            at.pop()   # a link leads from its own directory
            left[0] -= 1
            if left[0] <= 0 or to.startswith("/"):
                return None
            at = stays_inside(at + to.split("/"), links, left)
            if at is None:
                return None
    return at


def unpack(archive, name, root):
    """The archive's entries, all inside its one directory name/, under root.
    Directories and files come first and links last, so that nothing is ever
    written through a link."""
    try:
        with tarfile.open(archive, "r:gz") as tar:
            members = tar.getmembers()
            entries = {}
            for m in members:
                entry = m.name + "/" if m.isdir() else m.name
                parts = [p for p in m.name.split("/") if p not in ("", ".")]
                if not (entry == name or entry.startswith(name + "/")) or ".." in entry.split("/"):
                    die(f"the archive of {name} has {entry} outside of {name}/; nothing installed")
                if not (m.isdir() or m.isreg() or m.issym() or m.islnk()) or "\0" in m.name:
                    die(f"cannot unpack {archive}")
                entries["/".join(parts)] = m
            links = {path: m.linkname for path, m in entries.items() if m.issym()}
            for path, m in entries.items():
                parts = path.split("/")
                if any("/".join(parts[:i]) in links for i in range(1, len(parts))):
                    die(f"cannot unpack {archive}")   # an entry under a link
                if m.issym() and stays_inside(parts[:-1] + m.linkname.split("/"), links, [40]) is None \
                        or m.issym() and m.linkname.startswith("/"):
                    die(f"cannot unpack {archive}")
                if m.islnk():
                    other = entries.get("/".join(p for p in m.linkname.split("/") if p not in ("", ".")))
                    if other is None or not other.isreg():
                        die(f"cannot unpack {archive}")
            umask = os.umask(0)
            os.umask(umask)
            for path, m in entries.items():
                if m.isdir():
                    os.makedirs(os.path.join(root, path), exist_ok=True)
            for path, m in entries.items():
                if m.isreg():
                    out = os.path.join(root, path)
                    os.makedirs(os.path.dirname(out), exist_ok=True)
                    with tar.extractfile(m) as source, open(out, "wb") as f:
                        shutil.copyfileobj(source, f)
                    os.chmod(out, m.mode & 0o777 & ~umask)
            for path, m in entries.items():
                if m.islnk() or m.issym():
                    out = os.path.join(root, path)
                    os.makedirs(os.path.dirname(out), exist_ok=True)
                    if m.issym():
                        os.symlink(m.linkname, out)
                    else:
                        os.link(os.path.join(root, *m.linkname.split("/")), out)
            for path, m in sorted(entries.items(), reverse=True):   # a directory's mode after its contents
                if m.isdir():
                    os.chmod(os.path.join(root, path), m.mode & 0o777 & ~umask)
    except (tarfile.TarError, EOFError, zlib.error):
        die(f"cannot read the archive of {name}")
    except (OSError, ValueError):
        die(f"cannot unpack {archive}")


def install(name, version):
    """The checker NAME[@VERSION] of the latest release, downloaded, checked and
    installed (or already there): its version and directory."""
    scratch = []
    try:
        scratch.append(tempfile.mkdtemp(prefix=".tmp-"))
        release, checkers, local = index(scratch[0])
        found = next((c for c in checkers if c[0] == name and version in (None, c[1])), None)
        if found is None:
            die(f"no {name}{' ' if version else ''}{version or ''} for {target()} in release {release}")
        name, version, url, sha = found
        top = backends_dir()
        where = os.path.join(top, name, f"{version}-{target()}")
        if installed(where, name, version, sha):
            return version, where
        print(f"manyan: installing {name} {version} for {target()}", file=sys.stderr)
        try:
            os.makedirs(top, exist_ok=True)
            tmp = tempfile.mkdtemp(prefix=".tmp-", dir=top)
        except OSError:
            die(f"cannot make a directory in {top}")
        scratch.append(tmp)
        archive = os.path.join(tmp, "archive.tar.gz")
        fetch(url, archive, local)
        hashed = hashlib.sha256()
        with open(archive, "rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                hashed.update(chunk)
        if hashed.hexdigest() != sha:
            die(f"{url} has SHA-256 {hashed.hexdigest()}, not the index's {sha}; nothing installed")
        x = os.path.join(tmp, "x")
        os.mkdir(x)
        unpack(archive, name, x)
        if not os.access(os.path.join(x, name, "bin", name), os.X_OK):
            die(f"the archive of {name} has no bin/{name}; nothing installed")
        with open(os.path.join(x, "installed.json"), "w") as f:
            f.write(f'{{"checker": "{name}", "version": "{version}", "target": "{target()}", '
                    f'"release": "{release}", "sha256": "{sha}"}}\n')
        os.makedirs(os.path.join(top, name), exist_ok=True)
        for tries in (0, 1):   # where is the whole install or none: rename is atomic
            try:
                os.rename(x, where)
                break
            except OSError as e:
                if installed(where, name, version, sha):   # an install of the same made meanwhile
                    break
                if tries or e.errno not in (errno.EEXIST, errno.ENOTEMPTY):
                    die(f"cannot move the install to {where}: {e.strerror}")
                if not remove_tree(where):
                    die(f"cannot remove {where}, which is not this install")
        return version, where
    finally:
        for d in scratch:
            remove_tree(d)


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    name, at, version = (argv[1] if len(argv) == 2 else "").partition("@")
    if len(argv) != 2 or argv[0] != "-backend-install" or not word(name) or (at and not word(version)):
        print("usage: manyan -backend-install NAME[@VERSION]", file=sys.stderr)
        return 255
    for name_ in ("SIGINT", "SIGTERM", "SIGHUP"):
        if hasattr(signal, name_) and signal.getsignal(getattr(signal, name_)) != signal.SIG_IGN:
            signal.signal(getattr(signal, name_), signalled)
    try:
        version, where = install(name, version or None)
        print(f"{name} {version}: {where}")
        return 0
    except Error as e:
        print(e, file=sys.stderr)
    except OSError as e:
        print(f"manyan: {e}", file=sys.stderr)
    except Signalled as e:   # to die of it, as the program does
        signal.signal(e.args[0], signal.SIG_DFL)
        os.kill(os.getpid(), e.args[0])
    return 255


if __name__ == "__main__":
    sys.exit(main())
