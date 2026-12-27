"""The Python package's tlasm beyond tests/tlasm.py: its SSH refusal, and its git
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


def refusals(base):
    """An SSH source is the C program's: the message names the https form, and
    comes only when the source has to be read."""
    for i, url in enumerate(["git@example.org:a/b.git", "ssh://git@example.org:22/a/b.git/"]):
        project = base / f"ssh{i}"
        project.mkdir()
        (project / "tlasm.json").write_text(json.dumps({"tlasm": 1, "dependencies": {"b": {"git": url, "version": "1"}}}))
        p = subprocess.run([sys.executable, "-m", "manyan.tlasm", "-lock"], cwd=project, capture_output=True, text=True,
                           env=dict(ENV, PYTHONPATH=str(ROOT / "python")))
        want = f"tlasm: {url}: this package does not do SSH: write it https://example.org/a/b, or use the manyan program\n"
        check(p.returncode == 255 and p.stderr == want and not (project / "tlasm.lock").exists(),
              f"{url}: {p.returncode} {p.stderr}")


def main():
    seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        bounds()
        refusals(base)
        repo = make(base)
        want = objects_of(repo)
        every_object(repo, want)   # loose
        for options in [["--delta-base-offset"], []]:   # a delta's base by offset, and by name
            got = {}
            gitread.read_pack(pack_of(repo, *options), got)
            check(got == want, f"a pack {options} read differs from git's objects")
        fuzz_pack(pack_of(repo, "--delta-base-offset"), want, seeds)
        fuzz_pack(pack_of(repo), want, seeds)
        git(repo, "gc", "-q", "--aggressive")
        every_object(repo, want)   # packed, with packed-refs
        fuzz_repo(repo, base, want, seeds // 3)
    print("gitread.py: passed")


if __name__ == "__main__":
    main()
