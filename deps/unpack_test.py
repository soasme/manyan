#!/usr/bin/env python3
"""What unpack.h refuses, through link_test.

  unpack_test.py CMD...    CMD unpack ARCHIVE DIR: exits 0, or 1 if refused
"""

import io
import os
import subprocess
import sys
import tarfile
import tempfile
import zipfile


def file(name, data=b"x"):
    return (name, tarfile.REGTYPE, "", data)


def symlink(name, target):
    return (name, tarfile.SYMTYPE, target, b"")


def directory(name):
    return (name, tarfile.DIRTYPE, "", b"")


def hardlink(name, target):
    return (name, tarfile.LNKTYPE, target, b"")


GOOD = [
    file("./M.tla", b"hello"),
    file("a/b/N.tla"),
    symlink("a/b/up", "../../M.tla"),
    symlink("a/via", "b/../b/N.tla"),
    hardlink("a/H.tla", "M.tla"),
]
# what each would reach is beside the directory unpacked into: "out"
BAD = {
    "dot dot": [file("../out")],
    "dot dot inside": [file("a/../../out")],
    "absolute": [file("{outside}")],
    "backslash": [file("..\\out")],
    "drive letter": [file("c:out")],
    "symlink up": [symlink("s", "../out")],
    "symlink up from below": [symlink("a/s", "../../out")],
    "symlink absolute": [symlink("s", "{outside}")],
    "symlink through a symlink": [symlink("s", "."), symlink("t", "s/../out")],
    "file through a symlink": [file("d/x"), symlink("s", "d"), file("s/y")],
    "hard link up": [hardlink("h", "../out")],
    "hard link absolute": [hardlink("h", "{outside}")],
    # d/e/s stays inside; the same link as "h", at the top, does not
    "hard link to a symlink": [directory("d"), directory("d/e"),
                               symlink("d/e/s", "../.."), hardlink("h", "d/e/s")],
    "symlink chain": [symlink("a", "c/../.."), symlink("c", ".")],
    "symlink loop": [symlink("l", "l")],
    "hard link through a symlink": [symlink("s", "d/../.."), hardlink("h", "s/out")],
    "symlink then a refused entry": [symlink("s", "d/../.."), file("../out")],
    "fifo": [("p", tarfile.FIFOTYPE, "", b"")],
}


def write_tar(path, entries, outside):
    with tarfile.open(path, "w:gz", format=tarfile.PAX_FORMAT) as tar:
        for name, kind, target, data in entries:
            info = tarfile.TarInfo(name.format(outside=outside))
            info.type, info.linkname = kind, target.format(outside=outside)
            info.size = len(data)
            tar.addfile(info, io.BytesIO(data))


def write_zip(path, entries, outside):
    with zipfile.ZipFile(path, "w") as z:
        for name, _, _, data in entries:
            z.writestr(name.format(outside=outside), data)


def main(command):
    failures = 0
    cases = [("good", GOOD, write_tar), ("good zip", GOOD[:2], write_zip),
             ("dot dot zip", BAD["dot dot"], write_zip)]
    cases += [(name, entries, write_tar) for name, entries in BAD.items()]
    for name, entries, write in cases:
        with tempfile.TemporaryDirectory() as top:
            top = os.path.realpath(top)
            into = os.path.join(top, "into")
            os.mkdir(into)
            archive = os.path.join(top, "archive")
            write(archive, entries, os.path.join(top, "out"))
            done = subprocess.run([*command, "unpack", archive, into],
                                  capture_output=True, text=True, timeout=60)
            want = 0 if name.startswith("good") else 1
            beside = sorted(set(os.listdir(top)) - {"archive", "into"})
            ok = done.returncode == want and not beside
            if ok and name == "good":
                with open(os.path.join(into, "a/b/up"), "rb") as f:
                    ok = f.read() == b"hello"
                ok = ok and os.path.samefile(os.path.join(into, "M.tla"),
                                             os.path.join(into, "a/H.tla"))
            failures += not ok
            print(f"{'ok  ' if ok else 'FAIL'} {name}: exit {done.returncode}, want {want}. "
                  f"{done.stderr.strip()}" + (f" Beside it: {beside}" if beside else ""))
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    if not sys.argv[1:]:
        sys.exit(__doc__)
    main(sys.argv[1:])
