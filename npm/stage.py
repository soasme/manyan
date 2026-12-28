"""Lays out @soasme/manyan-cli from a release's archives.

    python3 npm/stage.py DIST OUT [--some]

DIST holds manyan-VERSION-OS-ARCH.tar.gz or .zip as a release does; OUT gets
the package, its binaries under bin/OS-ARCH and the version manyan.h's. Every
build must be there, unless --some."""
import json
import re
import shutil
import sys
import tarfile
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BUILDS = ["linux-x86_64", "linux-arm64", "macos-x86_64", "macos-arm64", "windows-x86_64"]
# the programs, and what goes beside them: the licences (the binary links other
# projects' libraries), and the certificates it reads there on Windows
KEPT = ("manyan", "manyan.exe", "cygwin1.dll", "LICENSE", "THIRD-PARTY-NOTICES", "cacert.pem")


def members(archive):
    """The (name, bytes) of the files to keep of a release archive."""
    if archive.suffix == ".zip":
        with zipfile.ZipFile(archive) as z:
            return [(Path(n).name, z.read(n)) for n in z.namelist() if Path(n).name in KEPT]
    with tarfile.open(archive) as t:
        return [(Path(m.name).name, t.extractfile(m).read()) for m in t.getmembers()
                if m.isfile() and Path(m.name).name in KEPT]


def main(dist, out, some=False):
    version = re.search(r'#define MANYAN_VERSION "(.*)"', (ROOT / "manyan.h").read_text()).group(1)
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    for build in BUILDS:
        suffix = "zip" if build.startswith("windows") else "tar.gz"
        archive = Path(dist) / f"manyan-{version}-{build}.{suffix}"
        if not archive.is_file():
            if some:
                continue
            sys.exit(f"npm/stage.py: no {archive}")
        directory = out / "bin" / build
        directory.mkdir(parents=True, exist_ok=True)
        for name, data in members(archive):
            (directory / name).write_bytes(data)
            (directory / name).chmod(0o755)
    package = json.loads((HERE / "package.json").read_text())
    package["version"] = version
    (out / "package.json").write_text(json.dumps(package, indent=2) + "\n")
    shutil.copy(HERE / "manyan.js", out)
    shutil.copy(HERE / "README.md", out)
    shutil.copy(ROOT / "LICENSE", out)


if __name__ == "__main__":
    main(*sys.argv[1:3], some="--some" in sys.argv[3:])
