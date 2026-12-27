"""The Python package's tlasm beyond tests/tlasm.py: its ssh transport, and its git
reader, python/manyan/gitread.py: every object of a
repository git packed, against git's own, and data damaged at random, which
must be refused as Corrupt or unreadable and not otherwise.

usage: gitread.py [SEEDS]
"""
import io
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))
from manyan import gitread   # noqa: E402

ENV = dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
           GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@example.org",
           GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@example.org")
# what tlasm takes for a repository it cannot read
REFUSED = (gitread.Corrupt, OSError, ValueError, OverflowError)


def check(cond, what):
    if not cond:
        sys.exit(f"gitread.py: FAILED: {what}")


def git(cwd, *args, data=None):
    return subprocess.run(["git", *args], cwd=cwd, env=ENV, check=True, input=data, capture_output=True).stdout


def objects_of(repo):
    """name: (type, content) of every object, as git has them."""
    out, found = io.BytesIO(git(repo, "cat-file", "--batch", "--batch-all-objects")), {}
    for line in iter(out.readline, b""):
        name, kind, size = line.split()
        found[name.decode()] = kind, out.read(int(size))
        out.read(1)
    return found


def make(base):
    """A repository whose files change little by little, so that git deltas them."""
    work = base / "work"
    work.mkdir()
    git(work, "init", "-q")
    lines = [f"line {i} {'x' * (i % 40)}\n" for i in range(3000)]
    for v in range(12):
        lines[v * 100] = f"changed in {v}\n"
        (work / "Big.tla").write_text("".join(lines))
        (work / "d").mkdir(exist_ok=True)
        (work / "d" / f"F{v}.tla").write_text(f"{v}\n")
        git(work, "add", "-A")
        git(work, "commit", "-qm", f"c{v}")
        git(work, "tag", *(["-a", "-m", "t"] if v % 2 else []), f"v1.{v}")
    return work


def every_object(repo, want):
    local = gitread.Local(str(repo))
    for name, found in want.items():
        check(local.get(name) == found, f"{repo}: object {name} differs from git's")
    check(local.get("0" * 40) is None, "an object that is not there")
    refs = local.refs()
    for line in git(repo, "show-ref", "--head", "-d").splitlines():
        name, ref = line.split()
        check(refs.get(ref) == name.decode(), f"{repo}: ref {ref} is {refs.get(ref)}, not {name}")


def pack_of(repo, *options):
    return git(repo, "pack-objects", "--all", "--stdout", "-q", *options, data=b"")


def damaged(data, r):
    data = bytearray(data)
    for _ in range(r.choice([1, 1, 2, 8])):
        at = r.randrange(len(data))
        how = r.randrange(4)
        if how == 0:
            data[at] ^= 1 << r.randrange(8)
        elif how == 1:
            data[at:at + 4] = bytes(r.randrange(256) for _ in range(4))
        elif how == 2:
            del data[at:]
        else:
            data[at:at] = bytes(r.randrange(256) for _ in range(r.randrange(1, 9)))
        if not data:
            break
    return bytes(data)


def fuzz_pack(pack, want, seeds):
    """Damage under a sound checksum, so that it reaches the entries."""
    for seed in range(seeds):
        r = random.Random(seed)
        body = damaged(pack[:-20], r)
        data = body + gitread.hashlib.sha1(body).digest()
        got = {}
        try:
            gitread.read_pack(data, got)
        except REFUSED:
            pass
        check(all(gitread.object_name(*v) == k for k, v in got.items()), f"seed {seed}: an object under another's name")


def fuzz_repo(repo, base, want, seeds):
    files = sorted(p for p in (repo / ".git" / "objects").rglob("*") if p.is_file() and p.suffix in (".idx", ".pack", ""))
    for seed in range(seeds):
        r = random.Random(seed)
        copy = base / "damaged"
        shutil.rmtree(copy, ignore_errors=True)
        shutil.copytree(repo, copy)
        hurt = copy / r.choice(files).relative_to(repo)
        hurt.chmod(0o644)
        hurt.write_bytes(damaged(hurt.read_bytes(), r))
        try:
            local = gitread.Local(str(copy))
            local.refs()
            for name in r.sample(sorted(want), 12):
                found = local.get(name)
                check(found is None or found == want[name], f"seed {seed}: {name} read wrong from a damaged repository")
        except REFUSED:
            pass


def small_pack(entries):
    body = b"PACK\0\0\0\2" + len(entries).to_bytes(4, "big") + b"".join(entries)
    return body + gitread.hashlib.sha1(body).digest()


def pack_entry(kind, content, base=b""):
    size, head = len(content), []
    c, size = kind << 4 | size & 15, size >> 4
    while size:
        head.append(c | 0x80)
        c, size = size & 0x7f, size >> 7
    return bytes(head + [c]) + base + zlib.compress(content)


def bounds():
    """Deltas count against what is read of a server, and a long chain of them
    whose bases come later takes no time to speak of."""
    def delta(base, made):
        return bytes([len(base), len(made), len(made)]) + made

    chain = [f"{i:06}".encode() for i in range(20000)]
    entries = [pack_entry(7, delta(a, b), bytes.fromhex(gitread.object_name(b"blob", a))) for a, b in zip(chain, chain[1:])]
    got, start = {}, time.time()
    gitread.read_pack(small_pack(entries[::-1] + [pack_entry(3, chain[0])]), got)
    check(len(got) == len(chain) and time.time() - start < 10, "a chain of deltas by name, in reverse")
    had, gitread.MAX_FETCH = gitread.MAX_FETCH, 1 << 20
    try:   # inserts of nothing much: deltas that are large and give little
        big = bytes([1, 1]) + b"\1y" * (1 << 18)
        base = bytes.fromhex(gitread.object_name(b"blob", b"x"))
        gitread.read_pack(small_pack([pack_entry(3, b"x")] + [pack_entry(7, big, base)] * 4), {})
    except gitread.Corrupt as e:
        check("too large" in str(e), f"deltas past the limit: {e}")
    else:
        check(False, "deltas past the limit were read")
    finally:
        gitread.MAX_FETCH = had


FAKE_SSH = """import json, os, sys
with open(os.environ["FAKE_LOG"], "a") as log:
    log.write(json.dumps([sys.argv[1:], os.environ.get("GIT_PROTOCOL")]) + "\\n")
if os.environ.get("FAKE_V0"):   # as an sshd that takes no GIT_PROTOCOL
    del os.environ["GIT_PROTOCOL"]
os.execvp("git", ["git", "upload-pack", os.environ["FAKE_REPO"]])
"""


def ssh(base, repo, want):
    """ssh carries the protocol: what it is run with, and what comes through it."""
    fake, log = base / "fake_ssh.py", base / "ssh.log"
    fake.write_text(FAKE_SSH)
    os.environ.update(ENV, GIT_SSH_COMMAND=f"'{sys.executable}' '{fake}'", FAKE_LOG=str(log), FAKE_REPO=str(repo))
    head = git(repo, "rev-parse", "HEAD").decode().strip()
    for url, args in [("git@example.org:a/it's.git", ["git@example.org", "git-upload-pack 'a/it'\\''s.git'"]),
                      ("ssh://git@example.org:2222/a/b%20c", ["-p", "2222", "git@example.org", "git-upload-pack '/a/b c'"]),
                      ("ssh://[::1]/~/b", ["::1", "git-upload-pack '~/b'"])]:
        log.write_text("")
        remote = gitread.Ssh(url)
        refs = remote.refs()
        check(refs.get(b"HEAD") == head and refs.get(b"refs/tags/v1.1^{}"), f"{url}: refs {refs}")
        remote.fetch([head], depth=1)
        check(remote.get(head) == want[head], f"{url}: the commit fetched")
        remote.fetch(sorted({v for k, v in refs.items() if not k.endswith(b"^{}")}))
        check(remote.objects == want, f"{url}: everything fetched")
        ran = [json.loads(line) for line in log.read_text().splitlines()]
        check(ran == [[["-o", "SendEnv=GIT_PROTOCOL", *args], "version=2"]] * 3, f"{url}: ssh ran with {ran}")
    os.environ["FAKE_V0"] = "1"
    remote = gitread.Ssh("git@example.org:a")
    refs = remote.refs()
    check(remote.version == 0 and refs.get(b"HEAD") == head and refs.get(b"refs/tags/v1.1^{}"), f"version 0: {refs}")
    remote.fetch([head], depth=1)
    check(remote.get(head) == want[head], "version 0: the commit fetched")
    remote.fetch(sorted({v for k, v in refs.items() if not k.endswith(b"^{}")}))
    check(remote.objects == want, "version 0: everything fetched")
    del os.environ["FAKE_V0"]
    for url in ["ssh://%2dx@example.org/a", "ssh://git@%2doProxyCommand=x/a", "ssh://git@example.org"]:
        try:
            gitread.Ssh(url)
        except gitread.Corrupt:
            pass
        else:
            check(False, f"{url} was taken")


def smart_http(repo, want):
    """Smart HTTP's two requests, answered by git, in versions 2 and 0."""
    head = git(repo, "rev-parse", "HEAD").decode().strip()
    for version in 2, 0:
        env = dict(ENV, GIT_PROTOCOL="version=2") if version == 2 else ENV

        class Served(gitread.Remote):
            def open(self, url, data=None):
                options = ["--stateless-rpc"] + (["--advertise-refs"] if data is None else [])
                out = subprocess.run(["git", "upload-pack", *options, str(repo)], env=env, input=data,
                                     check=True, capture_output=True).stdout
                if data is None:
                    out = gitread.pkt(b"# service=git-upload-pack\n") + b"0000" + out
                reply = io.BytesIO(out)
                reply.geturl = lambda: url
                return reply

        remote = Served("https://example.org/a")
        refs = remote.refs()
        check(remote.version == version and refs.get(b"HEAD") == head and refs.get(b"refs/tags/v1.1^{}"),
              f"https, version {version}: {refs}")
        remote.fetch([head], depth=1)
        check(remote.get(head) == want[head], f"https, version {version}: the commit fetched")
        remote.fetch(sorted({v for k, v in refs.items() if not k.endswith(b"^{}")}))
        check(remote.objects == want, f"https, version {version}: everything fetched")


def borrowed(base, repo):
    """A linked worktree, a submodule's work tree and a shared clone keep their
    objects elsewhere: each reads as the repository it borrows them from."""
    git(repo, "worktree", "add", "-q", str(base / "linked"), "HEAD")
    git(base, "clone", "-q", "--shared", str(repo), str(base / "shared"))
    git(base, "clone", "-q", "--shared", str(base / "shared"), str(base / "shared2"))
    superproject = base / "super"
    git(base, "init", "-q", str(superproject))
    git(superproject, "-c", "protocol.file.allow=always", "submodule", "add", "-q", str(repo), "sub")
    for where in "linked", "shared", "shared2", "super/sub":
        where = base / where
        head = git(where, "rev-parse", "HEAD").decode().strip()
        local = gitread.Local(str(where))
        refs = local.refs()
        check(refs.get(b"HEAD") == head, f"{where}: HEAD is {refs.get(b'HEAD')}, not {head}")
        want = objects_of(repo)
        for name in want:
            check(local.get(name) == want[name], f"{where}: object {name}")


def main():
    seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        bounds()
        repo = make(base)
        want = objects_of(repo)
        every_object(repo, want)   # loose
        ssh(base, repo, want)
        smart_http(repo, want)
        for options in [["--delta-base-offset"], []]:   # a delta's base by offset, and by name
            got = {}
            gitread.read_pack(pack_of(repo, *options), got)
            check(got == want, f"a pack {options} read differs from git's objects")
        fuzz_pack(pack_of(repo, "--delta-base-offset"), want, seeds)
        fuzz_pack(pack_of(repo), want, seeds)
        git(repo, "gc", "-q", "--aggressive")
        every_object(repo, want)   # packed, with packed-refs
        borrowed(base, repo)
        fuzz_repo(repo, base, want, seeds // 3)
    print("gitread.py: passed")


if __name__ == "__main__":
    main()
