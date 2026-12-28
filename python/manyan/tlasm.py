"""tlasm, the TLA+ spec manager (docs/tlasm.md): python -m manyan.tlasm -add,
-remove, -lock and -sync, with no git, curl or tar, and no dependency.
gitread.py reads git, over https, ssh (the one program run) and on disk.

It follows manyan.c's tl_* functions, whose messages and files are the
standard's (docs/tlasm.md, Conformance): change the two together."""
import contextlib
import hashlib
import http.client
import json
import os
import posixpath
import re
import stat
import sys
import urllib.parse

from manyan import gitread

HEX = frozenset("0123456789abcdef")
HOW = ("version", "tag", "commit")


class Error(Exception):
    """What ends a command, with the project unchanged."""


def die(message):
    raise Error("tlasm: " + message)


# ------------------------------------------------------------------- JSON

class Obj(list):
    """An object's members, [key, value] pairs, in order and with repeats."""

    def __init__(self, pairs=()):
        super().__init__([k, NULL if v is None else v] for k, v in pairs)

    def get(self, key):
        return next((v for k, v in self if k == key), None)

    def set(self, key, value):
        for pair in self:
            if pair[0] == key:
                pair[1] = value
                return
        self.append([key, value])


class Null:
    """A null member: there, unlike an absent one, as C has it."""


NULL = Null()


class Num:
    """A number, written back as it was read."""

    def __init__(self, raw):
        self.raw = raw


def get(j, key):
    return j.get(key) if isinstance(j, Obj) else None


def has(j, key):
    """Whether j has a member key, a null one too."""
    return isinstance(j, Obj) and any(k == key for k, _ in j)


def string(j, key):
    v = get(j, key)
    return v if isinstance(v, str) else None


def too_deep(j, depth=0):
    if depth > 64:
        return True
    if isinstance(j, Obj):
        return any(too_deep(v, depth + 1) for _, v in j)
    return isinstance(j, list) and any(too_deep(v, depth + 1) for v in j)


def not_json(_):
    raise ValueError


def parse(data, what):
    """A manifest or lock from its bytes, checked for the standard's version."""
    if data.startswith(b"\xef\xbb\xbf"):
        die(f"{what} starts with a byte order mark")
    try:
        j = json.loads(data.decode("utf-8", "surrogateescape"), object_pairs_hook=Obj,
                       parse_int=Num, parse_float=Num, parse_constant=not_json)
        if too_deep(j):
            raise ValueError
    except (ValueError, RecursionError):
        die(f"{what} is not valid JSON")
    if not isinstance(j, Obj):
        die(f"{what} is not a JSON object")
    version = j.get("tlasm")
    number = float(version.raw) if isinstance(version, Num) else 0
    if number < 1:
        die(f'{what} has no "tlasm": 1')
    if number not in (1, 2):
        die(f"{what} is of tlasm {number:g}, newer than this manyan's 2")
    return j


def compact(j):
    if isinstance(j, Obj):
        return "{" + ",".join(compact(k) + ":" + compact(v) for k, v in j) + "}"
    if isinstance(j, list):
        return "[" + ",".join(map(compact, j)) + "]"
    if j is NULL:
        return "null"
    return j.raw if isinstance(j, Num) else json.dumps(j, ensure_ascii=False)


def pretty(j, depth=0):
    """j on lines of their own, but an array of strings on one."""
    obj = isinstance(j, Obj)
    if not isinstance(j, list) or not j or (not obj and not any(isinstance(v, list) for v in j)):
        return compact(j)
    pad = "\n" + "  " * (depth + 1)
    items = [compact(k) + ": " + pretty(v, depth + 1) for k, v in j] if obj else [pretty(v, depth + 1) for v in j]
    return ("{" if obj else "[") + pad + ("," + pad).join(items) + "\n" + "  " * depth + ("}" if obj else "]")


def encode(text):
    """text's bytes: those that were not UTF-8 as they were read."""
    try:
        return text.encode("utf-8", "surrogateescape")
    except UnicodeEncodeError:   # a lone surrogate written as \udXXX
        return text.encode("utf-8", "surrogatepass")


def same(a, b):
    """Whether a and b are the same JSON, in any order of keys."""
    if type(a) is not type(b):
        return False
    if isinstance(a, Obj):
        return len(a) == len(b) and all(has(b, k) and same(v, b.get(k)) for k, v in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(map(same, a, b))
    if isinstance(a, Num):
        return float(a.raw) == float(b.raw)
    return a == b


# ------------------------------------------------------------------ files

def read(path):
    with open(path, "rb") as f:
        return f.read()


def read_manifest(path):
    """The manifest or lock at path, or None if there is none: one that cannot
    be read is an error, never taken for none."""
    try:
        return read(path)
    except FileNotFoundError:
        return None
    except OSError as e:
        die(f"{path}: cannot read it: {e.strerror}")


def staged(path):
    """Where path is written before it is renamed to it: this process's own."""
    return f"{path}.tmp{os.getpid()}"


def remove_quietly(path):
    try:
        os.remove(path)
    except OSError:
        pass


def stage_link(path, target):
    """A link to target, at staged(path)."""
    remove_quietly(staged(path))
    try:
        os.symlink(target, staged(path))
        return True
    except OSError:
        return False


def stage(path, data):
    """Writes staged(path), of path's mode, which a failure removes."""
    tmp = staged(path)
    try:
        with open(tmp, "wb") as f:
            try:
                mode = stat.S_IMODE(os.stat(path).st_mode)
            except OSError:
                pass
            else:
                os.chmod(tmp, mode)
            f.write(data)
        return True
    except OSError:
        remove_quietly(tmp)
        return False


def save_json(path, j):
    """A symlinked path (a manifest shared by projects) is written through."""
    at = os.path.realpath(path) if os.path.islink(path) else path
    ok = stage(at, encode(pretty(j) + "\n"))
    if ok:
        try:
            os.replace(staged(at), at)
        except OSError:
            ok = False
    if not ok:
        die(f"cannot write {at}")


def find_nearest():
    """The nearest directory at or above this one with a tlasm.json, as a
    prefix of its files' names, or None."""
    at = ""
    while True:
        if os.path.exists(at + "tlasm.json"):
            return at
        try:
            here, up = os.stat(at + "."), os.stat(at + "..")
        except OSError:
            return None
        if os.path.samestat(here, up):
            return None
        at += "../"


# ------------------------------------------------------------- paths, URLs

def file_name(path):
    """The last component of path, relative to a package's root with no empty,
    "." or ".." component, nor one a command would take for an option; else None."""
    parts = path.split("/")
    if any(not p or p.startswith("-") or p in (".", "..") or "\\" in p for p in parts):
        return None
    return parts[-1]


def module_file(path):
    name = file_name(path)
    if name and re.fullmatch(r"[A-Za-z0-9_]*[A-Za-z][A-Za-z0-9_]*\.tla", name):
        return name
    return None


def base_name(path):
    return path.rsplit("/", 1)[-1]


def version_of(tag):
    """A version tag: v?N(.N(.N)?)?"""
    m = re.fullmatch(r"v?([0-9]{1,18})(?:\.([0-9]{1,18})(?:\.([0-9]{1,18}))?)?", tag)
    return tuple(int(n or 0) for n in m.groups()) if m else None


def in_range(spec, v):
    """Whether v satisfies every comparator of the range spec."""
    ok, lower = True, False
    for word in filter(None, spec.split(" ")):
        op = word[:len(word) - len(word.lstrip("^<>="))]
        x = version_of(word[len(op):])
        if x is None:
            die(f'not a version range: "{spec}"')
        if op == "^":
            up = (x[0] + 1, 0, 0) if x[0] else (0, x[1] + 1, 0)
            ok, lower = ok and x <= v < up, True
        elif not op:
            ok, lower = ok and v == x, True
        elif op == ">=":
            ok, lower = ok and v >= x, True
        elif op == "<":
            ok = ok and v < x
        else:
            die(f'not a version range: "{spec}"')
    if not lower:
        die(f'a version range needs a lower bound, ^, >= or a version: "{spec}"')
    return ok


def trimmed(url):
    url = url.rstrip("/")
    return url[:-4] if len(url) > 4 and url.endswith(".git") else url


def source(url):
    """The source a URL names, the same for its https, ssh and user@host: forms."""
    scheme = "://" in url
    p = url.split("://", 1)[1] if scheme else url
    if url.startswith("file:"):
        p = url
    elif re.match(r"[^/:@]*@", p):
        p = p.split("@", 1)[1]
    if not scheme:
        p = p.replace(":", "/", 1)
    return trimmed(p)


def dashed(s):
    """Whether a part of s, split at /, : and @, starts with -."""
    return re.search(r"(^|[/:@])-", s) is not None


def url_ok(url, local):
    """An https://, ssh:// or user@host:path URL, or a file:// one from a file."""
    if dashed(url) or " " in url or "::" in url:
        return False
    if url.startswith(("https://", "ssh://")):
        return True
    if url.startswith("file://"):
        return local
    colon, at = url.find(":"), url.find("@")
    return 0 <= at < colon and "://" not in url and "/" not in url[:colon]


# ------------------------------------------------------------- workspaces

class Workspace:
    """A project's manifest and, of a workspace, its members': members is
    [directory from the root, manifest], "" and the root's own first."""

    def __init__(self, root, manifest):
        self.root, self.members, self.workspace = root, [("", manifest)], False

    def dir(self, rel):
        """The directory of member rel, as a prefix of a path."""
        return f"{self.root}{rel}/" if rel else self.root

    def member_at(self, path):
        """The member at the directory path, or None."""
        try:
            here = os.stat(path or ".")
        except OSError:
            return None
        for i, (rel, _) in enumerate(self.members):
            try:
                if os.path.samestat(here, os.stat(self.dir(rel) or ".")):
                    return i
            except OSError:
                pass
        return None

    def dependencies(self):
        """Each member's "dependencies" and "devDependencies" that is an object."""
        for _, manifest in self.members:
            for key in ("dependencies", "devDependencies"):
                if isinstance(get(manifest, key), Obj):
                    yield get(manifest, key)


def glob(pattern, rel):
    """Whether pattern names the directory rel: "*" is the one wildcard, any
    characters of a component but not the "." that begins one."""
    parts = [(r"(?!\.)" if part.startswith("*") else "") + "[^/]*".join(map(re.escape, part.split("*")))
             for part in pattern.split("/")]
    return re.fullmatch("/".join(parts), rel) is not None


def matches(patterns, rel):
    return type(patterns) is list and any(isinstance(p, str) and glob(p, rel) for p in patterns)


def peek(directory):
    """The manifest of the directory, or None."""
    path = directory + "tlasm.json"
    text = read_manifest(path)
    return None if text is None else parse(text, path)


def workspace_of(root):
    """The directory of the workspace that lists the project at root, else
    root: the first "workspace" above it is the only one asked."""
    if not os.path.exists(root or "."):
        return root
    real, below, at = os.path.realpath(root or "."), None, root
    while os.path.exists(at or "."):
        top = os.path.realpath(at or ".")
        if top == below:   # the file system's root is its own parent
            break
        manifest = peek(at)
        if has(manifest, "workspace"):
            if top == real:
                return at
            prefix, ws = os.path.join(top, ""), manifest.get("workspace")
            if real.startswith(prefix):
                rel = real[len(prefix):].replace(os.sep, "/")
                if matches(get(ws, "members"), rel) and not matches(get(ws, "exclude"), rel):
                    return at
            break
        below, at = top, at + "../"
    return root


def version_2(manifest):
    v = get(manifest, "tlasm")
    return isinstance(v, Num) and float(v.raw) == 2


def path_version(manifest, rel):
    """A manifest with a path dependency says "tlasm": 2, checked as it is
    read: a lock that is current resolves nothing."""
    for key in ("dependencies", "devDependencies"):
        t = get(manifest, key)
        if isinstance(t, Obj) and any(has(d, "path") for _, d in t) and not version_2(manifest):
            die(f'{rel}{"/" if rel else ""}tlasm.json: a path dependency needs "tlasm": 2')


def expand(root, rel, pattern):
    """The directories under the root that pattern names from rel."""
    part, slash, rest = pattern.partition("/")
    if "*" not in part:
        names = [part]
    else:
        try:
            names = [n for n in os.listdir((root + rel) or ".") if glob(part, n)
                     and os.path.isdir(root + (f"{rel}/{n}" if rel else n))]
        except OSError:
            names = []
    for name in names:
        at = f"{rel}/{name}" if rel else name
        if slash:
            yield from expand(root, at, rest)
        else:
            yield at


def load_workspace(root, manifest):
    """The project at root, its manifest given, and its workspace's members."""
    w = Workspace(root, manifest)
    path_version(manifest, "")
    if not has(manifest, "workspace"):
        return w
    w.workspace = True
    if not version_2(manifest):
        die('tlasm.json: a "workspace" needs "tlasm": 2')
    ws = manifest.get("workspace")
    members, exclude = get(ws, "members"), get(ws, "exclude")
    if type(members) is not list or (has(ws, "exclude") and type(exclude) is not list):
        die('tlasm.json: "workspace" takes a "members" array, and an "exclude" one if wanted')
    if any(not isinstance(p, str) or not file_name(p) for p in members + (exclude or [])):
        die('tlasm.json: "workspace" lists what is not a path under the root')
    seen = {""}
    for pattern in members:
        for rel in expand(root, "", pattern):
            if rel in seen or matches(exclude, rel):
                continue
            directory = w.dir(rel)
            m = peek(directory)
            if m is None and "*" in pattern:
                continue
            if m is None:
                die(f"workspace member {rel} has no tlasm.json")
            if has(m, "workspace"):
                die(f'{rel}/tlasm.json: a workspace member cannot have a "workspace"')
            if os.path.lexists(directory + "tlasm.lock"):
                die(f"{rel}/tlasm.lock: a workspace has one lock, at its root; delete this one")
            path_version(m, rel)
            seen.add(rel)
            w.members.append((rel, m))
    w.members[1:] = sorted(w.members[1:], key=lambda m: encode(m[0]))
    for i, (rel, m) in enumerate(w.members):
        for other, before in w.members[:i]:
            name = string(m, "name")
            if name is not None and string(before, "name") == name:
                die(f"{other or 'the root'} and {rel} are both named {name}")
    return w


# -------------------------------------------------------------------- git

# what reading a repository can fail with
UNREADABLE = (gitread.Corrupt, OSError, ValueError, OverflowError, http.client.HTTPException)


class Repo:
    """A source: its refs, and the objects of its commits."""
    made = {}

    def __init__(self, url):
        self.url, self._refs = url, None
        if not url.startswith(("https://", "file://")) and not gitread.has_ssh():
            https = re.sub(r"^([^/]*):[0-9]+(?=/|$)", r"\1", source(url))
            die(f"{url}: SSH needs an ssh program on PATH, or write it https://{https}")
        self.git = None   # a repository that cannot be opened has no refs, and no commit
        try:
            if url.startswith("file://"):
                self.git = gitread.Local(urllib.parse.unquote(url[len("file://"):], errors="surrogateescape"))
            else:
                self.git = gitread.Remote(url) if url.startswith("https://") else gitread.Ssh(url)
        except UNREADABLE as e:
            print(e, file=sys.stderr)

    @classmethod
    def of(cls, url):
        if url not in cls.made:
            cls.made[url] = cls(url)
        return cls.made[url]

    @contextlib.contextmanager
    def reading(self):
        try:
            yield
        except UNREADABLE as e:
            print(e, file=sys.stderr)
            die(f"cannot read {self.url}")

    def refs(self):
        """The refs, a tag's peeled as "name^{}" where it is annotated."""
        if self._refs is None:
            if self.git is None:
                die(f"cannot read {self.url}")
            with self.reading():
                self._refs = self.git.refs()
        return self._refs

    def tags(self):
        """(name, commit) of each tag, in the refs' order."""
        refs = self.refs()
        for ref in sorted(refs):
            if ref.startswith(b"refs/tags/") and not ref.endswith(b"^{}"):
                yield ref[len(b"refs/tags/"):].decode("utf-8", "surrogateescape"), refs.get(ref + b"^{}") or refs[ref]

    def tag_commit(self, tag):
        return next((commit for name, commit in self.tags() if name == tag), None)

    def head(self):
        sha = self.refs().get(b"HEAD")
        if not sha:
            die(f"cannot read {self.url}")
        return sha

    def get(self, name):
        with self.reading():
            return self.git.get(name)

    def peel(self, name):
        """(type, content) of what name names, through annotated tags, or None."""
        found = self.get(name)
        for _ in range(10):
            if found is None or found[0] != b"tag":
                break
            with self.reading():
                found = self.get(gitread.header(found[1], b"object"))
        return found

    def fetch(self, sha):
        """Asks a server for the commit sha: what it cannot give is not there."""
        try:
            self.git.fetch([sha], depth=1)
        except UNREADABLE:
            pass
        if self.git.get(sha) is None:   # a server that gives no commit by name: all its branches and tags
            try:
                self.git.fetch(sorted({v for k, v in self.refs().items()
                                       if k.startswith((b"refs/heads/", b"refs/tags/")) and not k.endswith(b"^{}")}))
            except UNREADABLE as e:
                print(e, file=sys.stderr)
            except Error as e:
                print(e, file=sys.stderr)

    def commit(self, sha):
        """The content of the commit named sha, fetched once."""
        found = None
        if len(sha) == 40 and self.git is not None:
            found = self.peel(sha)
            if found is None and isinstance(self.git, gitread.Remote):
                self.fetch(sha)
                found = self.peel(sha)
        if found is None or found[0] != b"commit":
            die(f"{self.url} has no commit {sha}")
        return found[1]

    def tree(self, name):
        """A tree's entries: {name: (mode, object name)}."""
        found = self.get(name)
        with self.reading():
            if found is None or found[0] != b"tree":
                raise gitread.Corrupt(f"there is no tree {name}")
            return {n: (mode, at) for mode, n, at in gitread.tree_entries(found[1])}

    def root(self, sha):
        content = self.commit(sha)
        with self.reading():
            return gitread.header(content, b"tree")

    def entry(self, sha, path):
        """(mode, object name) at path of commit sha, or None."""
        mode, at = stat.S_IFDIR, self.root(sha)
        for part in path.split("/"):
            if not stat.S_ISDIR(mode):
                return None
            found = self.tree(at).get(encode(part))
            if found is None:
                return None
            mode, at = found
        return mode, at

    def blob(self, sha, path):
        """The regular file at path of commit sha, or None if there is none."""
        found = self.entry(sha, path)
        if found is None:
            return None
        if not stat.S_ISREG(found[0]):
            die(f"{path} of {self.url} is not a regular file")
        content = self.get(found[1])
        if content is None or content[0] != b"blob":
            die(f"cannot read {path} of {self.url}")
        return content[1]

    def listing(self, sha):
        """("modules/" or "", its entries): the modules/ directory's, or else the root's."""
        found = self.entry(sha, "modules")
        if found and stat.S_ISDIR(found[0]):
            return "modules/", self.tree(found[1])
        return "", self.tree(self.root(sha))


# ------------------------------------------------------------- resolution

def check_name(name, by):
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", name):
        die(f"{by} requires a package of a bad name: {name}")


class Requirement:
    member = None   # the one a "path" names

    def __init__(self, name, dependency, by, local):
        self.name, self.by, self.git = name, by, string(dependency, "git")
        self.files = get(dependency, "modules")
        self.commit, self.tag, self.version = None, None, (0, 0, 0)
        check_name(name, by)
        given = [h for h in HOW if has(dependency, h)]
        self.how = given[-1] if given else None
        self.spec = string(dependency, self.how) if self.how else None
        if self.git is None or len(given) != 1 or self.spec is None:
            die(f'{by}: {name} takes "git" and one of "version", "tag" and "commit"')
        if not url_ok(self.git, local):
            die(f"{by}: {name}: not an https://, ssh:// or user@host:path URL: {self.git}")
        if self.how == "tag" and (not self.spec or dashed(self.spec) or any(c in self.spec for c in " \t\n:")):
            die(f"{by}: {name}: not a tag: {self.spec}")
        if self.how == "commit" and (len(self.spec) not in (40, 64) or not set(self.spec) <= HEX):
            die(f"{by}: {name}: not a commit's full name: {self.spec}")

    def take(self):
        """The commit: a range's lowest version tag, a tag's or itself."""
        if self.member is not None:   # the working tree's
            return
        repo = Repo.of(self.git)
        if self.how == "commit":
            self.commit = self.spec
        elif self.how == "tag":
            self.commit = repo.tag_commit(self.spec)
            if not self.commit:
                die(f"{self.name}: no tag {self.spec} in {self.git}")
            self.tag = self.spec
            self.version = version_of(self.tag) or (0, 0, 0)
        else:
            best = None   # of two tags of a version, the one with a v, then the first in byte order
            for tag, commit in repo.tags():
                v = version_of(tag)
                if v is None or not in_range(self.spec, v):
                    continue
                rank = (v, not tag.startswith("v"), encode(tag))
                if best is None or rank < best:
                    best, self.tag, self.commit, self.version = rank, tag, commit, v
            if best is None:
                die(f"{self.name}: no version tag of {self.git} satisfies {self.spec}")


class PathRequirement(Requirement):
    """{"path": ...}, of the member number source (None: a git package)."""

    def __init__(self, name, dependency, by, w, source_member):
        check_name(name, by)
        path = string(dependency, "path")
        if source_member is None:
            die(f"{by}: {name}: a package from git cannot take one by path")
        if path is None or any(has(dependency, k) for k in ("git", "tag", "commit")):
            die(f'{by}: {name} takes "path", with "version" if wanted')
        if not w.workspace:
            die(f"{by}: {name}: a path dependency needs a workspace that lists both")
        i = w.member_at(w.dir(w.members[source_member][0]) + path)
        if i is None:
            die(f"{by}: {name}: {path} is not a member of the workspace")
        if i == source_member:
            die(f"{by}: {name} is the package itself")
        rel, manifest = w.members[i]
        rel, named = rel or ".", string(manifest, "name")
        if named is not None and named != name:
            die(f"{by} requires {name} of {rel}, whose tlasm.json names it {named}")
        if i == 0 and named is None:
            die(f'{by}: {name}: the workspace\'s root needs a "name" to be a dependency')
        if has(dependency, "version"):
            spec, v = string(dependency, "version"), string(manifest, "version")
            if spec is None:
                die(f'{by}: {name}: "version" is not a string')
            if v is None or version_of(v) is None or not in_range(spec, version_of(v)):
                die(f"{by} requires version {spec} of {name}, which is {'not given' if v is None else v}")
        self.member, self.name, self.by, self.how, self.spec = i, name, by, "path", rel
        self.git = self.commit = f"path:{rel}"
        self.files, self.tag, self.version = get(dependency, "modules"), None, (0, 0, 0)


def requirements(manifest, key, by, local, w=None, source_member=None):
    deps = get(manifest, key)
    if not has(manifest, key):
        return []
    if not isinstance(deps, Obj):
        die(f'{by}: "{key}" is not an object')
    return [PathRequirement(name, d, by, w, source_member) if has(d, "path") else Requirement(name, d, by, local)
            for name, d in deps]


def manifest_at(repo, commit):
    data = repo.blob(commit, "tlasm.json")
    return None if data is None else parse(data, f"tlasm.json of {repo.url}")


def conflict(reqs, name):
    lines = [f"tlasm: conflicting requirements for {name}:"]
    lines += [f"  {r.by} requires the member {r.spec}" if r.member is not None
              else f"  {r.by} requires {r.how} {r.spec} of {r.git}" for r in reqs if r.name == name]
    raise Error("\n".join(lines))


class Package:
    # a member's, taken by path: from the root ("." the root), as a prefix,
    # and as its manifest says
    path = dir = version = None

    def __init__(self, name, git, commit, tag, hash=""):
        self.name, self.git, self.commit, self.tag, self.hash = name, git, commit, tag, hash
        self.files, self.text = [], []

    def add_file(self, path):
        if not file_name(path) or (len(path) > 4 and path.endswith(".tla") and not module_file(path)):
            die(f"{self.name}: not a file's path: {path}")
        self.files.append(path)

    def find_files(self, given):
        """The files the package gives: the dependency's "modules", its
        manifest's, or those of its modules/ directory or else its root."""
        repo = None if self.path else Repo.of(self.git)
        manifest = peek(self.dir) if self.path else manifest_at(repo, self.commit)
        more = get(manifest, "files")
        if given is None:
            given = get(manifest, "modules")
        if given is not None:
            for path in given if type(given) is list else []:
                path = path if isinstance(path, str) else ""
                if not module_file(path):
                    die(f"{self.name}: not a module's path: {path}")
                self.add_file(path)
        elif self.path:
            sub = "modules/"
            try:
                names = os.listdir(self.dir + "modules")
            except OSError:
                sub, names = "", os.listdir(self.dir or ".")
            for name in names:
                if len(name) > 4 and module_file(name) and is_regular(self.dir + sub + name):
                    self.add_file(sub + name)
        else:
            directory, entries = repo.listing(self.commit)
            for raw, (mode, _) in entries.items():
                name = raw.decode("utf-8", "surrogateescape")
                if stat.S_ISREG(mode) and len(name) > 4 and module_file(name):
                    self.add_file(directory + name)
        if not self.files:
            die(f'{self.name}: {self.git} gives no module: no "modules", and no .tla file in modules/ or its root')
        # a package's other files come with it, whatever modules are taken
        if isinstance(more, (str, list)):   # C reads a string as that many bad paths
            for path in more:
                path = path if type(more) is not str and isinstance(path, str) else ""
                if not file_name(path) or (len(path) > 4 and path.endswith(".tla")):
                    die(f'{self.name}: "files" lists what is not a module\'s: {path}')
                self.add_file(path)
        self.files.sort(key=lambda p: encode(base_name(p)))

    def read_blobs(self):
        self.text = []
        if self.path:
            for path in self.files:
                try:
                    if not is_regular(self.dir + path):
                        raise OSError
                    self.text.append(read(self.dir + path))
                except OSError:
                    die(f"{self.name}: {path} is not a file of {self.path}")
            return
        repo = Repo.of(self.git)
        for path in self.files:
            data = repo.blob(self.commit, path)
            if data is None:
                die(f"{self.name}: {path} is not in {self.git} at {self.commit}")
            self.text.append(data)

    def digest(self):
        """The standard's hash of the files' text."""
        lines = b"".join(hashlib.sha256(data).hexdigest().encode() + b"  " + encode(base_name(path)) + b"\n"
                         for path, data in zip(self.files, self.text))
        return "sha256:" + hashlib.sha256(lines).hexdigest()

    def link_to(self, file):
        """What tlasm_modules' link to a member's file is to be."""
        return f"../{file}" if self.path == "." else f"../{self.path}/{file}"

    def label(self):
        if self.path:
            return self.path
        return self.tag[:64] if self.tag else self.commit[:12]


def resolve(w):
    """The packages the manifests' dependencies take (docs/tlasm.md, Resolution)."""
    reqs, nroot = [], 0
    # the root's and its members', dev ones too: no package's dev ones
    for i, (rel, manifest) in enumerate(w.members):
        by = f"member {rel}" if i else "the project"
        for key in ("dependencies", "devDependencies"):
            reqs += requirements(manifest, key, by, True, w, i)
        if not i:
            nroot = len(reqs)
    i = 0
    while i < len(reqs):
        a = reqs[i]
        before = [r for r in reqs[:i] if r.name == a.name]
        if any(source(r.git) != source(a.git) for r in before):
            conflict(reqs, a.name)
        a.take()
        if a.member is None and not any(r.commit == a.commit for r in before):   # a member's are already in
            m = manifest_at(Repo.of(a.git), a.commit)
            name = string(m, "name")
            if name is not None and name != a.name:
                die(f"{a.by} requires {a.name} of {a.git}, whose tlasm.json names it {name}")
            if m is not None:
                by = f"{a.name} {a.tag[:64] if a.tag else a.commit[:12]}"
                reqs += requirements(m, "dependencies", by, a.git.startswith("file://"), w)
        i += 1
    packages = []
    for i, first in enumerate(reqs):
        name = first.name
        if any(r.name == name for r in reqs[:i]):
            continue
        pin = top = files = None
        for k in range(i, len(reqs)):
            a = reqs[k]
            if a.name != name:
                continue
            if a.how != "version":
                if pin and pin.commit != a.commit:
                    conflict(reqs, name)
                pin = pin or a
            elif not top or a.version > top.version:
                top = a
            if a.files is not None and files is None:
                files = a.files
            elif a.files is not None and k >= nroot and not same(a.files, files) and not (i < nroot and first.files is not None):
                conflict(reqs, name)
        chosen = pin or top
        ranges = [r.spec for r in reqs[i:] if r.name == name and r.how == "version"]
        tag = chosen.tag
        if pin:   # of the tags that pin the commit, one whatever the order
            for r in reqs[i:]:
                if r.name == name and r.how == "tag" and (tag is None or encode(r.tag) < encode(tag)):
                    tag = r.tag
        if pin and top:   # a version tag of the pinned commit that satisfies every range
            named, tag = tag, None
            for t, commit in Repo.of(pin.git).tags():
                v = version_of(t)
                if commit != pin.commit or v is None or (named and named != t):
                    continue
                if all([in_range(spec, v) for spec in ranges]):
                    tag = t
                    break
            if tag is None:
                conflict(reqs, name)
        elif top:
            for spec in ranges:
                if not in_range(spec, top.version):
                    conflict(reqs, name)
        package = Package(name, chosen.git, chosen.commit, tag)
        if chosen.member is not None:
            rel, member = w.members[chosen.member]
            package.path, package.dir, package.version = chosen.spec, w.dir(rel), string(member, "version")
        package.find_files(files)
        packages.append(package)
    return packages


def check_required(lock):
    """A lock with no package for what it requires, as a bad merge leaves one,
    is broken: installed as it is, it would remove modules (#1508)."""
    all_, members = get(lock, "packages"), get(lock, "members")
    for entry in [lock] + ([m for _, m in members] if isinstance(members, Obj) else []):
        for key in ("requires", "devRequires"):
            required = get(entry, key)
            for name, _ in required if isinstance(required, Obj) else []:
                if not (isinstance(all_, Obj) and has(all_, name)):
                    die(f"tlasm.lock: no package for {name}, which it requires; delete tlasm.lock and run manyan -sync")


def locked_packages(lock, root):
    check_required(lock)
    packages = []
    all_ = get(lock, "packages")
    for name, j in all_ if isinstance(all_, Obj) else []:
        git, commit, hash, files = string(j, "git"), string(j, "commit"), string(j, "hash"), get(j, "files")
        path = string(j, "path")
        bad = hash is None or type(files) is not list or len(encode(hash)) != 71
        if path is not None:
            bad = bad or (path != "." and not file_name(path))
            git = commit = f"path:{path}"
        else:
            bad = bad or (git is None or commit is None or not url_ok(git, True)
                          or len(commit) < 40 or not set(commit) <= HEX)
        if bad:
            die(f"tlasm.lock: a bad entry for {name}")
        package = Package(name, git, commit, string(j, "tag"), hash)
        if path is not None:
            package.path, package.version = path, string(j, "version")
            package.dir = root if path == "." else f"{root}{path}/"
        for path in files:
            package.add_file(path if isinstance(path, str) else "")
        packages.append(package)
    return packages


# -------------------------------------------------------------- installing

def names_of(packages):
    return {base_name(f) for p in packages for f in p.files}


def modules_in(directory):
    try:
        return [f for f in os.listdir(directory) if len(f) > 4 and f.endswith(".tla")]
    except OSError:
        return []


def is_regular(path):
    """Whether path is a regular file, and no link to one."""
    try:
        return stat.S_ISREG(os.lstat(path).st_mode)
    except OSError:
        return False


def no_links(directory):
    """Whether directory takes no symlink, so a member's file there is a copy.
    On Windows too, as the manyan program there always copies."""
    if sys.platform in ("win32", "cygwin"):
        return True
    probe = f"{directory}/.tlasm-link{os.getpid()}"
    try:
        os.symlink("x", probe)
    except OSError:
        return True
    remove_quietly(probe)
    return False


def is_link(path, target):
    try:
        return os.readlink(path) == target
    except OSError:
        return False


def installed(directory, packages):
    """Whether tlasm_modules holds the files, each package's of its hash, and
    no other .tla file: a member's as links, a git package's as files."""
    if not set(modules_in(directory)) <= names_of(packages):
        return False
    for p in packages:
        for f in p.files:
            path = f"{directory}/{base_name(f)}"
            if p.path:
                if not is_link(path, p.link_to(f)) and (os.path.islink(path) or not no_links(directory)):
                    return False
            elif os.path.islink(path):
                return False
        try:
            p.text = [read(f"{directory}/{base_name(f)}") for f in p.files]
        except OSError:
            return False
        if p.digest() != p.hash:
            return False
    return True


def install(directory, packages, old, current):
    """Makes the directory's .tla files those of packages. All the new files
    are written before one replaces an old: a failed write changes none; nor
    does a directory named as a module that could not give way."""
    try:
        os.mkdir(directory)
    except FileExistsError:
        pass
    except OSError:
        die(f"cannot make {directory}")
    wanted, had = names_of(packages), names_of(old)
    for name in modules_in(directory):
        path = f"{directory}/{name}"
        if os.path.islink(path) or not os.path.isdir(path):
            continue
        if name in wanted:
            die(f"cannot write {path}: it is a directory")
        try:
            os.rmdir(path)   # an empty one goes
        except OSError as e:
            die(f"cannot remove {path}: {e.strerror}")
        if name not in had:
            print(f"tlasm: removed {path}, which is not in tlasm.lock")
    stagedfiles = []
    try:
        for p in packages:
            for f, data in zip(p.files, p.text):
                path = f"{directory}/{base_name(f)}"
                target = p.link_to(f) if p.path else None
                if target and is_link(path, target):
                    continue
                linked = os.path.islink(path)
                try:
                    before = read(path)
                except OSError:
                    before = None
                copy = target is not None and no_links(directory)
                if before == data and not linked and (target is None or copy):
                    continue
                if current and before is not None and before != data:
                    print(f"tlasm: restored {path}, which did not match tlasm.lock")
                if copy:
                    print(f"tlasm: copied {path}, as this system makes no symlink: run manyan -sync after editing {p.path}")
                if not (stage_link(path, target) if target and not copy else stage(path, data)):
                    die(f"cannot write {path}")
                stagedfiles.append(path)
        while stagedfiles:
            path = stagedfiles[0]
            try:
                os.replace(staged(path), path)
            except OSError:
                die(f"cannot write {path}")
            stagedfiles.pop(0)
    finally:
        for path in stagedfiles:
            remove_quietly(staged(path))
    # other files are removed only as the old lock listed them
    for p in old:
        for f in p.files:
            name = base_name(f)
            if not (len(name) > 4 and name.endswith(".tla")) and name not in wanted:
                remove(f"{directory}/{name}", missing_ok=True)
    for name in modules_in(directory):
        if name in wanted:
            continue
        path = f"{directory}/{name}"
        remove(path)
        if current or name not in had:
            print(f"tlasm: removed {path}, which is not in tlasm.lock")


def remove(path, missing_ok=False):
    try:
        os.remove(path)
    except OSError as e:
        if not (missing_ok and isinstance(e, FileNotFoundError)):
            die(f"cannot remove {path}: {e.strerror}")


# ---------------------------------------------------------------- commands

def table(manifest, key):
    t = get(manifest, key)
    return Obj() if t is None else t


def plural(n):
    return f"{n} package{'' if n == 1 else 's'}"


def member_requires(w):
    """A lock's "members": what each member requires, of those that require."""
    all_ = Obj()
    for rel, manifest in w.members[1:]:
        entry = Obj()
        for key, to in (("dependencies", "requires"), ("devDependencies", "devRequires")):
            deps = get(manifest, key)
            if isinstance(deps, (list, str)) and deps:   # C counts a string's length
                entry.set(to, deps)
        if entry:
            all_.set(rel, entry)
    return all_


def is_current(lock, w):
    """Whether lock is of the manifests' dependencies and devDependencies."""
    version, root = get(lock, "tlasm"), w.members[0][1]
    return (isinstance(version, Num) and float(version.raw) == (2 if w.workspace else 1)
            and same(get(lock, "requires"), table(root, "dependencies"))
            and same(table(lock, "devRequires"), table(root, "devDependencies"))
            and same(table(lock, "members"), member_requires(w)))


def paths_current(w, packages):
    """Whether the lock's members are as their directories now are."""
    for p in packages:
        if not p.path:
            continue
        m = next((manifest for rel, manifest in w.members if (rel or ".") == p.path), None)
        if m is None or string(m, "name") not in (None, p.name) or string(m, "version") != p.version:
            return False
        q = Package(p.name, p.git, p.commit, None)
        q.path, q.dir = p.path, p.dir
        # the "modules" the first requirement of it that has one gives
        q.find_files(next((get(t.get(p.name), "modules") for t in w.dependencies()
                           if has(t.get(p.name), "modules")), None))
        if q.files != p.files:
            return False
        q.read_blobs()
        if q.digest() != p.hash:
            return False
    return True


def sync(w, manifest, edited, installing, locked, frozen):
    """docs/tlasm.md, Commands: writes the lock if it is not of the manifest's
    dependencies (never if frozen, an error if locked), then, to install,
    makes tlasm_modules match it; and the manifest, if edited."""
    lock_path, directory = w.root + "tlasm.lock", w.root + "tlasm_modules"
    text = read_manifest(lock_path)
    lock = None if text is None else parse(text, lock_path)
    deps, dev = table(w.members[0][1], "dependencies"), table(w.members[0][1], "devDependencies")
    old = locked_packages(lock, w.root)
    current = lock is not None and (frozen or (is_current(lock, w) and paths_current(w, old)))
    if frozen and lock is None:
        die("there is no tlasm.lock; run manyan -lock")
    # a lock is committed as a manifest is: one it is installed from names a
    # file:// package only where the manifest has a file:// dependency
    local = any((string(d, "git") or "").startswith("file://") for t in w.dependencies() for _, d in t)
    if current and not local:
        for p in old:
            if p.git.startswith("file://"):
                die(f"tlasm.lock: {p.name} is a file:// package, which tlasm.json has no way to reach")
    if locked and not current:
        die("tlasm.lock is out of date with tlasm.json; run manyan -lock" if lock is not None
            else "there is no tlasm.lock; run manyan -lock")
    if current and (not installing or installed(directory, old)):
        if edited:
            save_json(edited, manifest)
        print(f"tlasm: {plural(len(old))} up to date" if installing else "tlasm: tlasm.lock is up to date")
        return
    packages = old if current else resolve(w)
    seen = {}   # a file name in lower case: its package and name
    for p in packages:
        for o in [] if current else old:
            if p.tag and o.tag == p.tag and source(p.git) == source(o.git) and p.commit != o.commit:
                die(f"{p.name}: tag {p.tag} of {p.git} moved from {o.commit} to {p.commit}; "
                    "to take it, delete tlasm.lock and run manyan -sync")
        p.read_blobs()
        digest = p.digest()
        if current and p.path and digest != p.hash:
            die(f"{p.name}: the files of {p.path} do not have tlasm.lock's hash {p.hash}, but {digest}")
        if current and digest != p.hash:
            die(f"{p.name}: the files of {p.git} at {p.commit} do not have tlasm.lock's hash {p.hash}, but {digest}")
        p.hash = digest
        # one file name each, on a file system that ignores case too
        for f in p.files:
            name = base_name(f)
            key = encode(name).lower()
            if key in seen:
                if seen[key] is p:
                    die(f"{p.name} gives {name} twice")
                die(f"{seen[key].name} and {p.name} both give module file {name}")
            seen[key] = p
    if installing:
        install(directory, packages, old, current)
    if not current:
        entries = Obj()
        for p in packages:
            if p.path:
                entry = Obj([("path", p.path)] + ([] if p.version is None else [("version", p.version)]))
            else:
                entry = Obj([("git", p.git), ("commit", p.commit)] + ([("tag", p.tag)] if p.tag else []))
            entry += [["files", list(p.files)], ["hash", p.hash]]
            entries.set(p.name, entry)
        members = member_requires(w)
        out = Obj([("tlasm", Num("2" if w.workspace else "1")), ("requires", deps)]
                  + ([("devRequires", dev)] if dev else []) + ([("members", members)] if members else [])
                  + [("packages", entries)])
        save_json(lock_path, out)
    if edited:
        save_json(edited, manifest)
    print(f"tlasm: {'installed' if installing else 'locked'} {plural(len(packages))}")

    def change(sign, p, others):
        if not any(o.name == p.name and o.commit == p.commit for o in others):
            print(f" {sign} {p.name} {p.label()}")

    for p in [] if current else old:
        change("-", p, packages)
    for p in packages:   # what the lock gains, or all of a current one's
        change("+", p, [] if current else old)


def new_dependency(url, tag):
    """The dependency -add writes for url, at tag if given: a version tag's
    range, another tag, or a commit; and its name, the package's own or the
    URL's last part."""
    if not url_ok(url, True):
        die(f"not an https://, ssh://, file:// or user@host:path URL: {url}")
    repo = Repo.of(url)
    commit = found = None
    if tag and len(tag) in (40, 64) and set(tag) <= HEX:
        commit, tag = tag, None
    elif tag is not None:
        commit = repo.tag_commit(tag)
        if not commit:
            die(f"no tag {tag} in {url}")
        found = tag
    else:
        best = None
        for t, c in repo.tags():
            v = version_of(t)
            if v is not None and (best is None or v > best):
                best, found, commit = v, t, c
    if not commit:
        commit = repo.head()
    if found is not None and version_of(found) is not None:
        digits = found[1:] if found.startswith("v") else found
        how = ("version", ("^" if digits.count(".") >= 2 else ">=") + digits)
    else:
        how = ("tag", found) if found is not None else ("commit", commit)
    name = string(manifest_at(repo, commit), "name")
    if name is None:
        name = re.split(r"[/:]", trimmed(url))[-1]
    return Obj([("git", url), how]), name


def new_path_dependency(w, cur, directory):
    """The dependency -add writes, from the member cur, for the member at
    directory; and its name."""
    if not w.workspace:
        die(f"{directory}: a path dependency needs a workspace that lists both")
    i = w.member_at(directory)
    if i is None:
        die(f"{directory} is not a member of the workspace")
    rel, manifest = w.members[i]
    name = string(manifest, "name")
    if name is None:
        name = base_name(rel)
    if not name:
        die(f'{directory}: the workspace\'s root needs a "name" to be a dependency')
    d = Obj([("path", posixpath.relpath("/" + rel, "/" + w.members[cur][0]))])
    v = string(manifest, "version")
    if v is not None and version_of(v) is not None:
        digits = v[1:] if v.startswith("v") else v
        d.set("version", ("^" if digits.count(".") >= 2 else ">=") + digits)
    return d, name


def usage():
    print("usage: manyan -add [-dev] URL[@TAG] | DIR | -remove NAME | -lock [-locked] | -sync [-locked | -frozen] | -test",
          file=sys.stderr)
    return 255


def command(argv):
    verb = argv[0] if argv else ""
    add, removing, syncing = verb == "-add", verb == "-remove", verb == "-sync"
    to_dev = add and len(argv) == 3 and argv[1] == "-dev"
    flag = not add and not removing and len(argv) == 2
    locked = flag and argv[1] == "-locked"
    frozen = flag and syncing and argv[1] == "-frozen"
    if verb not in ("-add", "-remove", "-lock", "-sync") or len(argv) != 1 + (add or removing) + (locked or frozen) + to_dev:
        return usage()
    here = find_nearest()
    if here is None:
        if not add:
            die("no tlasm.json here or above")
        here = ""
    root, path = workspace_of(here), here + "tlasm.json"
    top = peek(root)
    w = load_workspace(root, parse(b'{"tlasm": 1}', path) if top is None else top)
    cur = w.member_at(here)
    if cur is None:
        die(f"{path}: not a member of the workspace above it")
    manifest = w.members[cur][1]

    def member(key, make):
        if not has(manifest, key):
            if not make:
                return None
            manifest.set(key, Obj())
        t = manifest.get(key)
        if not isinstance(t, Obj):
            die(f'{path}: "{key}" is not an object')
        return t

    deps = member("dependencies", True)
    dev = member("devDependencies", to_dev)
    if add:
        target = dev if to_dev else deps
        url, tag = argv[-1], None   # an @ past the URL's host starts the tag
        # a directory, written as one, is a member to take by path
        if url.startswith(("/", "./", "../")) or url in (".", ".."):
            dependency, name = new_path_dependency(w, cur, url)
            if not version_2(manifest):
                manifest.set("tlasm", Num("2"))
        else:
            start = url.find("/", url.index("://") + 3) if "://" in url else url.find(":")
            at = url.find("@", start) if start >= 0 else -1
            if at >= 0:
                url, tag = url[:at], url[at + 1:]
            dependency, name = new_dependency(url, tag)
        files = get(get(target, name), "modules")
        if files is not None:
            dependency.set("modules", files)
        target.set(name, dependency)
    elif removing:
        for t in (deps, dev or Obj()):
            k = next((k for k, pair in enumerate(t) if pair[0] == argv[1]), None)
            if k is not None:
                del t[k]
                break
        else:
            die(f"{path}: no dependency {argv[1]}")
    for name, _ in dev or []:
        if has(deps, name):
            die(f'{path}: {name} is in both "dependencies" and "devDependencies"')
    sync(w, manifest, path if add or removing else None, verb != "-lock", locked, frozen)
    return 0


def main(argv=None):
    """Runs one command in the current directory's project; its exit status."""
    argv = sys.argv[1:] if argv is None else argv
    try:
        return command(argv)
    except Error as e:
        print(e, file=sys.stderr)
    except OSError as e:
        print(f"tlasm: {e}", file=sys.stderr)
    finally:
        sys.stdout.flush()
        Repo.made = {}
    return 255


if __name__ == "__main__":
    sys.exit(main())
