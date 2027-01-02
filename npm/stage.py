"""Lays out @soasme/manyan-cli and its platform packages from a release's archives.

    python3 npm/stage.py DIST OUT [--some]

DIST holds manyan-VERSION-OS-ARCH.tar.gz or .zip as a release does. OUT gets
one directory for each package, with the version manyan.h's: manyan-cli, the
launcher, and manyan-cli-OS-CPU, a build's binary, named after Node's
process.platform and process.arch. Every build must be there, unless --some."""
import json
import re
import shutil
import sys
import tarfile
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
# the release's builds, and the platform and CPUs of Node that run each; a
# Windows on ARM runs the x86_64 one, emulated
BUILDS = {
    "linux-x86_64": ("linux", ["x64"]),
    "linux-arm64": ("linux", ["arm64"]),
    "macos-x86_64": ("darwin", ["x64"]),
    "macos-arm64": ("darwin", ["arm64"]),
    "windows-x86_64": ("win32", ["x64", "arm64"]),
}
# the programs, and what goes beside them: the licences (the binary links other
# projects' libraries), and the certificates it reads there on Windows
KEPT = ("manyan", "manyan.exe", "cygwin1.dll", "LICENSE", "THIRD-PARTY-NOTICES", "cacert.pem")


def target(build):
    """The suffix of a build's package name: linux-x64 for linux-x86_64."""
    platform, cpus = BUILDS[build]
    return f"{platform}-{cpus[0]}"


def members(archive):
    """The (name, bytes) of the files to keep of a release archive."""
    if archive.suffix == ".zip":
        with zipfile.ZipFile(archive) as z:
            return [(Path(n).name, z.read(n)) for n in z.namelist() if Path(n).name in KEPT]
    with tarfile.open(archive) as t:
        return [(Path(m.name).name, t.extractfile(m).read()) for m in t.getmembers()
                if m.isfile() and Path(m.name).name in KEPT]


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def main(dist, out, some=False):
    version = re.search(r'#define MANYAN_VERSION "(.*)"', (ROOT / "manyan.h").read_text()).group(1)
    out = Path(out)
    package = json.loads((HERE / "package.json").read_text())
    package["version"] = version
    package["optionalDependencies"] = {}
    for build, (platform, cpus) in BUILDS.items():
        suffix = "zip" if build.startswith("windows") else "tar.gz"
        archive = Path(dist) / f"manyan-{version}-{build}.{suffix}"
        if not archive.is_file():
            if some:
                continue
            sys.exit(f"npm/stage.py: no {archive}")
        name = f"{package['name']}-{target(build)}"
        package["optionalDependencies"][name] = version
        directory = out / name.split("/")[1]
        (directory / "bin").mkdir(parents=True, exist_ok=True)
        for file, data in members(archive):
            (directory / "bin" / file).write_bytes(data)
            (directory / "bin" / file).chmod(0o755)
        shutil.copy(ROOT / "LICENSE", directory)
        write_json(directory / "package.json", {
            "name": name,
            "version": version,
            "description": f"The manyan binary for {platform} on {' and '.join(cpus)}, for @soasme/manyan-cli.",
            "os": [platform],
            "cpu": cpus,
            "files": ["bin/", "LICENSE"],
            **{key: package[key] for key in ("repository", "author", "license")},
        })
    directory = out / package["name"].split("/")[1]
    directory.mkdir(parents=True, exist_ok=True)
    write_json(directory / "package.json", package)
    shutil.copy(HERE / "manyan.js", directory)
    shutil.copy(HERE / "README.md", directory)
    shutil.copy(ROOT / "LICENSE", directory)


if __name__ == "__main__":
    main(*sys.argv[1:3], some="--some" in sys.argv[3:])
