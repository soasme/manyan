"""The Python package's git reader, python/manyan/gitread.py: every object of a
repository git packed, against git's own, and data damaged at random, which
must be refused as Corrupt or unreadable and not otherwise.

usage: gitread.py [SEEDS]
"""
import io
import os
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "python"))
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


def main():
    seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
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
