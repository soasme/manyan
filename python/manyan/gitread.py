"""Enough of git to read a commit's files, for tlasm: protocol v2 over https and
ssh, and a repository on this machine. Nothing is written.

What it reads is untrusted: every length and offset is checked, corrupt data
raises Corrupt, and an object is kept under the SHA-1 of what it holds, so
that none can pass for another."""
import base64
import contextlib
import hashlib
import mmap
import os
import re
import shutil
import subprocess
import threading
import urllib.parse
import urllib.request
import zlib

MAX_OBJECT = 1 << 28   # bytes of one object, and
MAX_FETCH = 1 << 30    # of what one server sends, or its objects hold
MAX_DELTAS = 10000     # a chain of them; git packs 4095 at most
TYPES = {1: b"commit", 2: b"tree", 3: b"blob", 4: b"tag"}
OFS_DELTA, REF_DELTA = 6, 7


class Corrupt(Exception):
    """Data that is not what git writes, or more than is read of it."""


def object_name(kind, data):
    return hashlib.sha1(b"%s %d\0" % (kind, len(data)) + data).hexdigest()


def inflate(data, at, size=None, limit=MAX_OBJECT):
    """The zlib stream at data[at:], of size bytes if given, and where it ends."""
    z, out, n = zlib.decompressobj(), [], 0
    want = limit if size is None else size
    if want > limit:
        raise Corrupt("an object is too large")
    try:
        while not z.eof:
            chunk = data[at:at + 65536]
            if not chunk:
                raise Corrupt("the data ends inside an object")
            at += len(chunk)
            while chunk and not z.eof:
                piece = z.decompress(chunk, want - n + 1)
                n += len(piece)
                if n > want:
                    raise Corrupt("an object is longer than it says")
                out.append(piece)
                chunk = z.unconsumed_tail
    except zlib.error as e:
        raise Corrupt(str(e))
    if size is not None and n != size:
        raise Corrupt("an object is shorter than it says")
    return b"".join(out), at - len(z.unused_data)


def byte(data, at):
    if not 0 <= at < len(data):
        raise Corrupt("the data ends inside an object")
    return data[at]


def varint(data, at):
    """A little-endian number of 7 bits a byte, as a delta's sizes are."""
    n = shift = 0
    while True:
        c = byte(data, at)
        at, n, shift = at + 1, n | (c & 0x7f) << shift, shift + 7
        if not c & 0x80:
            return n, at
        if shift > 56:
            raise Corrupt("a number is too long")


def apply_delta(base, delta):
    have, at = varint(delta, 0)
    size, at = varint(delta, at)
    if have != len(base) or size > MAX_OBJECT:
        raise Corrupt("a delta does not fit its base")
    out = bytearray()
    while at < len(delta):
        op = delta[at]
        at += 1
        if op & 0x80:   # copy from the base: the offset's and length's bytes there are
            offset = length = 0
            for i in range(7):
                if op & 1 << i:
                    c = byte(delta, at)
                    at += 1
                    if i < 4:
                        offset |= c << 8 * i
                    else:
                        length |= c << 8 * (i - 4)
            length = length or 0x10000
            if offset + length > len(base):
                raise Corrupt("a delta copies what its base has not")
            out += base[offset:offset + length]
        else:   # insert what follows
            if not op or at + op > len(delta):
                raise Corrupt("a bad delta")
            out += delta[at:at + op]
            at += op
        if len(out) > size:
            break
    if len(out) != size:
        raise Corrupt("a delta does not give the size it says")
    return bytes(out)


def entry(data, at):
    """The pack entry at data[at:]: its type, content, base (an offset or a
    name, for a delta) and end."""
    start = at
    c = byte(data, at)
    at, kind, size, shift = at + 1, c >> 4 & 7, c & 15, 4
    while c & 0x80:
        c = byte(data, at)
        at, size, shift = at + 1, size | (c & 0x7f) << shift, shift + 7
        if shift > 60:
            raise Corrupt("a number is too long")
    base = None
    if kind == OFS_DELTA:
        c = byte(data, at)
        at, back = at + 1, c & 0x7f
        while c & 0x80:
            c = byte(data, at)
            at, back = at + 1, (back + 1) << 7 | c & 0x7f
            if back > start:
                break
        if not 0 < back <= start:
            raise Corrupt("a delta's base is outside its pack")
        base = start - back
    elif kind == REF_DELTA:
        if at + 20 > len(data):
            raise Corrupt("the data ends inside an object")
        base = bytes(data[at:at + 20]).hex()
        at += 20
    elif kind not in TYPES:
        raise Corrupt("an object of no type")
    content, end = inflate(data, at, size)
    return kind, content, base, end


def read_pack(data, objects):
    """Adds the objects of the pack data, each as name: (type, content)."""
    if len(data) < 32 or data[:4] != b"PACK" or data[4:8] not in (b"\0\0\0\2", b"\0\0\0\3"):
        raise Corrupt("not a pack")
    if hashlib.sha1(data[:-20]).digest() != data[-20:]:
        raise Corrupt("a pack's checksum is wrong")
    count, at, total = int.from_bytes(data[8:12], "big"), 12, 0
    body = memoryview(data)[:-20]
    at_offset, deltas = {}, {}

    def count_bytes(content):
        nonlocal total
        total += len(content)
        if total > MAX_FETCH:
            raise Corrupt("the objects are too large")

    def add(offset, kind, content):
        name = object_name(kind, content)
        objects[name] = at_offset[offset] = (kind, content)
        return name

    for _ in range(count):
        offset = at
        kind, content, base, at = entry(body, at)
        count_bytes(content)
        if base is None:
            add(offset, TYPES[kind], content)
        else:
            deltas.setdefault(base, []).append((offset, content))
    if at != len(body):
        raise Corrupt("a pack holds more than it counts")
    # a base may itself be a delta, and by name may come later: from each object
    # there is, the deltas on it, and on what those give
    ready = [b for b in deltas if b in (at_offset if isinstance(b, int) else objects)]
    while ready:
        base = ready.pop()
        kind, content = at_offset[base] if isinstance(base, int) else objects[base]
        for offset, delta in deltas.pop(base, ()):
            made = apply_delta(content, delta)
            count_bytes(made)
            name = add(offset, kind, made)
            ready += [b for b in (offset, name) if b in deltas]
    if deltas:
        raise Corrupt("a delta's base is missing")


def tree_entries(data):
    """(mode, name, object name) of each entry of a tree."""
    at = 0
    while at < len(data):
        space = data.find(b" ", at)
        nul = data.find(b"\0", space + 1)
        if space < 0 or nul < 0 or nul + 21 > len(data) or not re.fullmatch(rb"[0-7]{1,7}", data[at:space]):
            raise Corrupt("a bad tree")
        yield int(data[at:space], 8), data[space + 1:nul], data[nul + 1:nul + 21].hex()
        at = nul + 21


def header(data, key):
    """The object name on the first line of a commit ("tree") or tag ("object")."""
    m = re.match(key + rb" ([0-9a-f]{40})\n", data)
    if not m:
        raise Corrupt("a bad commit or tag")
    return m[1].decode()


# ------------------------------------------------------------- over https

class HttpsOnly(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not newurl.startswith("https://"):
            raise Corrupt(f"redirected to {newurl}, which is not an https:// URL")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def pkt(line):
    return b"%04x%s" % (len(line) + 4, line)


def packets(stream):
    """The lines of a pkt-line stream: bytes, or None for a flush or delimiter."""
    total = 0
    while True:
        head = stream.read(4)
        if not head:
            return
        if len(head) != 4 or not re.fullmatch(rb"[0-9a-fA-F]{4}", head):
            raise Corrupt("not git's protocol")
        n = int(head, 16)
        if n < 4:
            yield None
            continue
        line = stream.read(n - 4)
        total += n
        if len(line) != n - 4 or total > MAX_FETCH:
            raise Corrupt("the server's reply is cut short or too large")
        if line.startswith(b"ERR "):
            raise Corrupt(line[4:].decode("utf-8", "replace").strip())
        yield line


class Remote:
    """A repository over https, speaking git's protocol version 2, or 0 to a
    server that takes no version."""

    def __init__(self, url):
        self.url, self.objects, self.login = url, {}, None
        self.version = self.caps = self.advertised = None
        parts = urllib.parse.urlsplit(url)
        if "@" in parts.netloc:   # user[:password]@host, which urllib does not take
            user, host = parts.netloc.rsplit("@", 1)
            name, _, password = user.partition(":")
            login = f"{urllib.parse.unquote(name)}:{urllib.parse.unquote(password)}"
            self.login = host, "Basic " + base64.b64encode(login.encode()).decode()
            self.url = urllib.parse.urlunsplit(parts._replace(netloc=host))
        self.opener = urllib.request.build_opener(HttpsOnly)

    def learn(self, lines):
        """What a server says first: its version and capabilities, and in
        version 0 its refs."""
        lines = [line.rstrip(b"\n") for line in lines if not line.startswith(b"# ")]
        if b"version 2" in lines:
            self.version, self.caps = 2, lines
            return
        refs, caps = {}, None
        for line in lines:
            line, nul, more = line.partition(b"\0")
            if nul:
                caps = more.split(b" ")
            m = re.fullmatch(rb"([0-9a-f]{40}) (.+)", line)
            if m and m[2] != b"capabilities^{}":
                refs[m[2]] = m[1].decode()
        if caps is None:
            raise Corrupt("not git's protocol")
        self.version, self.caps, self.advertised = 0, caps, refs

    def open(self, url, data=None):
        headers = {"Git-Protocol": "version=2", "User-Agent": "git/2.0 (tlasm)"}
        if data is not None:
            headers["Content-Type"] = "application/x-git-upload-pack-request"
            headers["Accept"] = "application/x-git-upload-pack-result"
        request = urllib.request.Request(url, data, headers)
        if self.login and urllib.parse.urlsplit(url).netloc == self.login[0]:
            request.add_unredirected_header("Authorization", self.login[1])   # to its own host alone
        return self.opener.open(request, timeout=300)

    def hello(self):
        if self.version is None:
            query = "/info/refs?service=git-upload-pack"
            with self.open(self.url.rstrip("/") + query) as reply:
                at = reply.geturl()
                lines = [line for line in packets(reply) if line is not None]
            if not at.endswith(query):
                raise Corrupt(f"redirected to {at}, which is not a repository's")
            self.learn(lines)
            self.url = at[:-len(query)]   # a redirect's base is the repository's

    @contextlib.contextmanager
    def talk(self, request):
        """The reply to request(), asked once the server's version is known;
        None where it has nothing to ask."""
        self.hello()
        body = request()
        if body is None:
            yield None
            return
        with self.open(self.url + "/git-upload-pack", body) as reply:
            yield reply

    def command(self, name, args):
        """A command of version 2."""
        return pkt(b"command=" + name + b"\n") + b"0001" + b"".join(pkt(a + b"\n") for a in args) + b"0000"

    def refs(self):
        """Name: object name of HEAD, the branches and the tags, an annotated
        tag's commit at "name^{}"."""
        args = [b"peel", b"ref-prefix HEAD", b"ref-prefix refs/heads/", b"ref-prefix refs/tags/"]
        refs = {}
        # version 0 has told them already
        with self.talk(lambda: self.command(b"ls-refs", args) if self.version == 2 else None) as reply:
            if self.version == 0:
                return dict(self.advertised)
            for line in packets(reply):
                if line is None:
                    continue
                words = line.rstrip(b"\n").split(b" ")
                if len(words) < 2 or not re.fullmatch(rb"[0-9a-f]{40}", words[0]):
                    continue
                refs[words[1]] = words[0].decode()
                for word in words[2:]:
                    if word.startswith(b"peeled:"):
                        refs[words[1] + b"^{}"] = word[7:].decode("ascii", "replace")
        return refs

    def fetch(self, wants, depth=None):
        sent = {}

        def request():
            if self.version == 2:
                args = [b"ofs-delta", b"no-progress"] + [b"want " + w.encode() for w in wants]
                args += [b"deepen %d" % depth] if depth else []
                return self.command(b"fetch", args + [b"done"])
            sent["band"] = b"side-band-64k" in self.caps
            sent["deepen"] = bool(depth) and b"shallow" in self.caps
            caps = [c for c in (b"side-band-64k", b"ofs-delta", b"no-progress") if c in self.caps]
            lines = [b"want " + w.encode() for w in wants]
            lines[0] += b" " + b" ".join(caps)
            lines += [b"deepen %d" % depth] if sent["deepen"] else []
            return b"".join(pkt(line + b"\n") for line in lines) + b"0000" + pkt(b"done\n")

        pack = bytearray()
        with self.talk(request) as reply:
            lines = packets(reply)
            if self.version == 0:
                if sent["deepen"]:
                    for line in lines:   # the shallow commits, to a flush
                        if line is None:
                            break
                if not next(lines, b"").startswith((b"NAK", b"ACK")):
                    raise Corrupt("the server sends no pack")
                if not sent["band"]:
                    pack += reply.read(MAX_FETCH + 1)
                    if len(pack) > MAX_FETCH:
                        raise Corrupt("the server's reply is too large")
            packed = self.version == 0
            for line in lines:
                if line == b"packfile\n":
                    packed = True
                elif packed and line:
                    if line[0] == 1:
                        pack += line[1:]
                    elif line[0] == 3:
                        raise Corrupt(line[1:].decode("utf-8", "replace").strip())
        read_pack(bytes(pack), self.objects)

    def get(self, name):
        return self.objects.get(name)


# --------------------------------------------------------------- over ssh

def ssh_parts(url):
    """(port or None, [user@]host, path) of an ssh://[user@]host[:port]/path or
    [user@]host:path URL."""
    if url.startswith("ssh://"):
        host, slash, path = url[len("ssh://"):].partition("/")
        host, path = urllib.parse.unquote(host), urllib.parse.unquote(slash + path)
        if path.startswith("/~"):
            path = path[1:]
        user, at, host = host.rpartition("@")
        m = re.fullmatch(r"\[([^]]*)\](?::([0-9]*))?|([^:]*)(?::([0-9]*))?", host)
        if not m:
            raise Corrupt(f"{url}: not a host and a port")
        host, port = m[1] or m[3], m[2] or m[4]
    else:
        host, _, path = url.partition(":")
        user, at, host = host.rpartition("@")
        port = None
    if not host or not path or host.startswith("-") or user.startswith("-"):
        raise Corrupt(f"{url}: not a user, host and path for ssh")
    return port, user + at + host, path


def has_ssh():
    return bool(os.environ.get("GIT_SSH_COMMAND") or os.environ.get("GIT_SSH") or shutil.which("ssh"))


class Ssh(Remote):
    """A repository over ssh, which carries the protocol and does nothing else
    of git's. As git finds it: GIT_SSH_COMMAND, a line of the shell's, else the
    program GIT_SSH names, else ssh."""

    def __init__(self, url):
        self.url, self.objects = url, {}
        self.version = self.caps = self.advertised = None
        port, host, path = ssh_parts(url)
        given = os.environ.get("GIT_SSH_COMMAND")
        # the arguments are the shell's "$@", never part of the line
        ssh = ["sh", "-c", given + ' "$@"', given] if given else [os.environ.get("GIT_SSH") or "ssh"]
        quoted = "'" + path.replace("'", "'\\''").replace("!", "'\\!'") + "'"   # as git quotes it
        self.argv = (ssh + ["-o", "SendEnv=GIT_PROTOCOL"] + (["-p", port] if port else [])
                     + [host, "git-upload-pack " + quoted])

    @contextlib.contextmanager
    def talk(self, request):
        """One connection for one request: the reply's stream."""
        process = subprocess.Popen(self.argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                   env=dict(os.environ, GIT_PROTOCOL="version=2"))

        def send(body):   # beside the reading, so that neither side waits on a full pipe
            try:
                process.stdin.write(body)
                process.stdin.close()
            except (OSError, ValueError):
                pass

        writer = None
        try:
            hello = []
            for line in packets(process.stdout):
                if line is None:
                    break
                hello.append(line)
            self.learn(hello)
            body = request()
            if body is None or self.version == 2:
                body = (body or b"") + b"0000"   # no more commands
            writer = threading.Thread(target=send, args=(body,), daemon=True)
            writer.start()
            yield process.stdout
        finally:
            process.kill()
            process.wait()
            if writer:
                writer.join()
            process.stdout.close()


# --------------------------------------------------------- on this machine

def text_of(path):
    with open(path, "rb") as f:
        return f.read()


def first_line(path, default=""):
    try:
        return text_of(path).decode("utf-8", "surrogateescape").strip()
    except (FileNotFoundError, NotADirectoryError, IsADirectoryError):
        return default


class Local:
    """A repository on this machine: bare or a work tree's, a linked worktree
    or a submodule too, with the objects it borrows from others."""

    def __init__(self, path):
        for at in (os.path.join(path, ".git"), path, path + ".git"):
            if os.path.isfile(at):   # a .git that is a file names the directory
                named = first_line(at)
                if not named.startswith("gitdir:"):
                    continue
                at = os.path.join(os.path.dirname(at), named[len("gitdir:"):].strip())
            if os.path.isfile(os.path.join(at, "HEAD")):
                break
        else:
            raise Corrupt(f"{path} is not a git repository")
        self.dir, self.cache, self.packs = at, {}, None
        # a linked worktree keeps its refs and objects in the common directory
        common = first_line(os.path.join(at, "commondir"))
        self.common = os.path.join(at, common) if common else at
        self.stores = [os.path.join(self.common, "objects")]
        for store in self.stores:   # and each one's alternates, which the loop reaches
            if len(self.stores) >= 16:
                break
            for line in first_line(os.path.join(store, "info", "alternates")).splitlines():
                other = os.path.join(store, line)
                if line and not line.startswith("#") and os.path.isdir(other):
                    self.stores.append(other)
        if not os.path.isdir(self.stores[0]):
            raise Corrupt(f"{path} is not a git repository")

    def refs(self):
        refs, last = {}, None
        try:
            for line in text_of(os.path.join(self.common, "packed-refs")).splitlines():
                if re.match(rb"[0-9a-f]{40} ", line):
                    last = line[41:]
                    refs[last] = line[:40].decode()
                elif re.fullmatch(rb"\^[0-9a-f]{40}", line) and last:
                    refs[last + b"^{}"] = line[1:].decode()
        except FileNotFoundError:
            pass
        for top, _, files in os.walk(os.path.join(self.common, "refs")):
            for f in files:
                name = os.fsencode(os.path.relpath(os.path.join(top, f), self.common)).replace(os.sep.encode(), b"/")
                value = text_of(os.path.join(top, f)).strip()
                if re.fullmatch(rb"[0-9a-f]{40}", value):
                    refs[name] = value.decode()
                    refs.pop(name + b"^{}", None)
        for name in [n for n in refs if n.startswith(b"refs/tags/") and not n.endswith(b"^{}")]:
            at = refs[name]
            for _ in range(10):   # tags of tags
                found = self.get(at)
                if found is None or found[0] != b"tag":
                    break
                at = header(found[1], b"object")
            if at != refs[name]:
                refs[name + b"^{}"] = at
        head = text_of(os.path.join(self.dir, "HEAD")).strip()
        head = refs.get(head[5:]) if head.startswith(b"ref: ") else head.decode("ascii", "replace")
        if head:
            refs[b"HEAD"] = head
        return refs

    def open_packs(self):
        """(index, pack) of each pack, both mapped."""
        self.packs = []
        for directory in (os.path.join(store, "pack") for store in self.stores):
            for f in sorted(os.listdir(directory)) if os.path.isdir(directory) else []:
                if f.endswith(".idx"):
                    maps = []
                    for path in (os.path.join(directory, f), os.path.join(directory, f[:-4] + ".pack")):
                        with open(path, "rb") as opened:
                            maps.append(mmap.mmap(opened.fileno(), 0, access=mmap.ACCESS_READ))
                    if maps[0][:8] != b"\xfftOc\0\0\0\2":
                        raise Corrupt(f"{f} is not a pack's index of version 2")
                    self.packs.append(maps)

    def offset(self, index, name):
        """Where the pack of index has name, or None."""
        def number(at, n=4):
            if at + n > len(index):
                raise Corrupt("a pack's index is cut short")
            return int.from_bytes(index[at:at + n], "big")

        first = name[0]
        low, high = number(8 + 4 * (first - 1)) if first else 0, number(8 + 4 * first)
        count = number(8 + 4 * 255)
        names = 8 + 4 * 256
        if not low <= high <= count or names + 28 * count > len(index):
            raise Corrupt("a bad pack index")
        while low < high:
            middle = (low + high) // 2
            found = index[names + 20 * middle:names + 20 * middle + 20]
            if found == name:
                at = number(names + 24 * count + 4 * middle)
                if at & 0x80000000:
                    at = number(names + 28 * count + 8 * (at & 0x7fffffff), 8)
                return at
            low, high = (middle + 1, high) if found < name else (low, middle)
        return None

    def loose(self, name):
        for store in self.stores:
            try:
                data = text_of(os.path.join(store, name[:2], name[2:]))
            except FileNotFoundError:
                continue
            whole, _ = inflate(data, 0, limit=MAX_OBJECT + 64)
            head, nul, content = whole.partition(b"\0")
            m = re.fullmatch(rb"(commit|tree|blob|tag) ([0-9]+)", head)
            if not nul or not m or int(m[2]) != len(content):
                raise Corrupt(f"a bad object {name}")
            return m[1], content
        return None

    def packed(self, name, depth):
        if self.packs is None:
            self.open_packs()
        for index, pack in self.packs:
            at = self.offset(index, bytes.fromhex(name))
            if at is None:
                continue
            deltas = []
            while True:   # the chain of deltas down to a whole object, then applied back up
                kind, content, base, _ = entry(pack, at)
                if base is None:
                    found = TYPES[kind], content
                    break
                deltas.append(content)
                if len(deltas) > MAX_DELTAS:
                    raise Corrupt("too long a chain of deltas")
                if isinstance(base, int):
                    at = base
                    continue
                at = self.offset(index, bytes.fromhex(base))
                if at is None:   # in another pack, or loose
                    found = self.get(base, depth + 1)
                    if found is None:
                        raise Corrupt("a delta's base is missing")
                    break
            for delta in reversed(deltas):
                found = found[0], apply_delta(found[1], delta)
            return found
        return None

    def get(self, name, depth=0):
        if name not in self.cache:
            if depth > 64:
                raise Corrupt("too long a chain of deltas")
            found = self.loose(name) or self.packed(name, depth)
            if found is not None and object_name(*found) != name:
                raise Corrupt(f"object {name} holds something else")
            self.cache[name] = found
        return self.cache[name]
