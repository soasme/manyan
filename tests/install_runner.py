#!/usr/bin/env python3
"""make install puts the command, the library and its headers in place, the
library links no network or archive code, and a program builds against it."""
import os
import platform
import subprocess
import sys
import tempfile
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

ROOT = Path(__file__).resolve().parent.parent
MAC = platform.system() == "Darwin"
SHARED = "libmanyan.dylib" if MAC else "libmanyan.so"
# What the shared library may load: the C library's own.
SYSTEM = ("libc.", "libm.", "libpthread.", "libdl.", "librt.", "libSystem.", "ld-linux", "libgcc_s.", "libc.musl")
PROGRAM = """#include <manyan.h>
#include <manyan-std.h>
int main(int argc, char **argv) {
    ManyanOptions o = {.spec = argc > 1 ? argv[1] : "", .check_deadlock = 1};
    return manyan_std_init() ? 1 : manyan_check(&o);
}
"""
SPEC = """---- MODULE One ----
VARIABLE x
Init == x = 1
Next == x' = x
====
"""


def loaded(library):
    if MAC:
        lines = subprocess.run(["otool", "-L", library], capture_output=True, text=True, check=True).stdout.splitlines()[1:]
        return [line.split()[0] for line in lines if line.split()[0] != str(library) and not line.split()[0].endswith("/" + SHARED)]
    lines = subprocess.run(["readelf", "-d", library], capture_output=True, text=True, check=True).stdout.splitlines()
    return [line.split("[")[1].rstrip("]") for line in lines if "(NEEDED)" in line]


def main():
    with tempfile.TemporaryDirectory() as scratch:
        prefix = Path(scratch) / "prefix"
        subprocess.run(["make", "-s", "install", "PGO_TOOLS=", f"PREFIX={prefix}"], cwd=ROOT, check=True)
        installed = sorted(str(path.relative_to(prefix)) for path in prefix.rglob("*") if path.is_file())
        expected = sorted(["bin/manyan", "include/manyan-std.h", "include/manyan.h", "lib/libmanyan.a", f"lib/{SHARED}"])
        assert installed == expected, f"installed {installed}"
        extra = [name for name in loaded(prefix / "lib" / SHARED) if not Path(name).name.startswith(SYSTEM)]
        assert not extra, f"{SHARED} loads {extra}"
        (Path(scratch) / "use.c").write_text(PROGRAM)
        (Path(scratch) / "One.tla").write_text(SPEC)
        (Path(scratch) / "One.cfg").write_text("INIT Init\nNEXT Next\n")
        ran = subprocess.run([prefix / "bin" / "manyan", "One"], cwd=scratch, capture_output=True, text=True)
        assert ran.returncode == 0 and "No error has been found" in ran.stdout, f"command: {ran.returncode} {ran.stdout}{ran.stderr}"
        compiler = os.environ.get("CC", "cc")
        for name, library in (("static", [prefix / "lib" / "libmanyan.a"]), ("shared", [f"-L{prefix / 'lib'}", "-lmanyan"])):
            subprocess.run([compiler, "-std=c11", f"-I{prefix / 'include'}", "use.c", *library, "-lm", "-pthread", "-o", name],
                           cwd=scratch, check=True)
            ran = subprocess.run([Path(scratch) / name, "One"], cwd=scratch, capture_output=True, text=True,
                                 env={**os.environ, "LD_LIBRARY_PATH": str(prefix / "lib")})
            assert ran.returncode == 0 and "No error has been found" in ran.stdout, f"{name}: {ran.returncode} {ran.stdout}{ran.stderr}"
    print("install                    ok")


if __name__ == "__main__":
    sys.exit(main())
