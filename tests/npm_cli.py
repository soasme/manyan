"""The npm command line package runs the release binary as it is.

usage: npm_cli.py DIST

Stages the packages from DIST's archives (npm/stage.py) and packs each. The
main package must be small and hold no binary. It and this platform's package
are installed into an empty project from the tarballs, offline, and `npx manyan`
is compared with the binary the platform package carries: -version, a check that
ends in a violation, and, but on Windows, one whose configuration is standard
input. Installed alone, it says which package is missing."""
import json
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zipfile
from pathlib import Path
import tmpdirs  # noqa: E402,F401  (#1744)

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "npm"))
import stage  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
MODEL = "---- MODULE D ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 3\n====\n"


def run(command, cwd, stdin=""):
    done = subprocess.run(command, cwd=cwd, input=stdin, capture_output=True, text=True, timeout=300)
    # the lines of a report that differ between any two runs: times, and the
    # trace spec's name, which carries one
    lines = [l for l in done.stdout.splitlines() if not l.startswith(("Starting...", "Finished in", "Running ", "Trace exploration spec path:"))
             and " at (" not in l]
    return done.returncode, lines


def build():
    """This platform's name in the release archives'."""
    system = {"Linux": "linux", "Darwin": "macos", "Windows": "windows"}[platform.system()]
    arch = "arm64" if platform.machine().lower() in ("arm64", "aarch64") and system != "windows" else "x86_64"
    return f"{system}-{arch}"


def missing(dist, directory):
    """The licences and certificates of this platform's archive that are not
    in DIRECTORY, beside the binary."""
    archive = next(p for p in Path(dist).iterdir()
                   if p.name.startswith("manyan-") and not p.name.startswith("manyan-sem-")
                   and p.name.endswith((f"-{build()}.tar.gz", f"-{build()}.zip")))
    if archive.suffix == ".zip":
        with zipfile.ZipFile(archive) as z:
            names = {Path(n).name for n in z.namelist()}
    else:
        with tarfile.open(archive) as t:
            names = {Path(n).name for n in t.getnames()}
    wanted = names & {"LICENSE", "THIRD-PARTY-NOTICES", "cacert.pem"}
    return sorted(n for n in wanted if not (directory / n).is_file())


def npm_install(npm, project, *packages, omit=False):
    """Installs PACKAGES (tarballs) into PROJECT from disk alone."""
    project.mkdir()
    (project / "package.json").write_text("{}")
    subprocess.run([npm, "install", "--offline", "--silent", "--no-audit", "--no-fund", *(["--omit=optional"] if omit else []),
                    *map(str, packages)], cwd=project, check=True)


def main(dist):
    npm, npx = shutil.which("npm"), shutil.which("npx")
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp).resolve()
        staged = tmp / "staged"
        subprocess.run([sys.executable, str(ROOT / "npm" / "stage.py"), dist, str(staged), "--some"], check=True)
        tarballs = {}
        for package in sorted(staged.iterdir()):
            subprocess.run([npm, "pack", "--silent", str(package)], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
            tarballs[package.name] = next(tmp.glob(f"soasme-{package.name}-*.tgz"))
        failed = []
        for name, tarball in tarballs.items():
            print(f"{name:32} {tarball.stat().st_size:>10} bytes")
        # the main package is the launcher alone, and lists each platform package at its version
        main_package = json.loads((staged / "manyan-cli" / "package.json").read_text())
        with tarfile.open(tarballs["manyan-cli"]) as t:
            files = sorted(m.name for m in t.getmembers())
        if tarballs["manyan-cli"].stat().st_size > 100_000 or files != ["package/LICENSE", "package/README.md", "package/manyan.js", "package/package.json"]:
            failed.append(f"the main package is {tarballs['manyan-cli'].stat().st_size} bytes of {files}")
        for name, version in main_package["optionalDependencies"].items():
            platform_package = json.loads((staged / name.split("/")[1] / "package.json").read_text())
            if (version != main_package["version"] or platform_package["version"] != version
                    or not platform_package["os"] or not platform_package["cpu"]):
                failed.append(f"{name}: {version}, {platform_package}")
        target = f"manyan-cli-{stage.target(build())}"
        host = staged / target
        native = host / "bin" / ("manyan.exe" if build().startswith("windows") else "manyan")
        project = tmp / "project"
        npm_install(npm, project, tarballs["manyan-cli"], tarballs[target])
        (project / "D.tla").write_text(MODEL)
        (project / "D.cfg").write_text("INIT Init\nNEXT Next\nINVARIANT Inv\n")
        cfg = (project / "D.cfg").read_text()
        cases = [(["-version"], "", 0), (["D"], "", 12)]
        # Cygwin opens no native parent's pipe as /dev/stdin, under npm or not.
        if not build().startswith("windows"):
            cases.append((["D", "-config", "/dev/stdin"], cfg, 12))
        for args, stdin, status in cases:
            ours, theirs = run([npx, "--no-install", "manyan", *args], project, stdin), run([str(native), *args], project, stdin)
            if ours != theirs or ours[0] != status:
                failed.append(f"{args}: {ours}\n  the binary: {theirs}")
        if absent := missing(dist, native.parent):
            sys.exit(f"npm command line: not beside the binary: {absent}")
        # without its platform package (npm --omit=optional), it says which and how to install it
        bare = tmp / "bare"
        npm_install(npm, bare, tarballs["manyan-cli"], omit=True)
        done = subprocess.run([npx, "--no-install", "manyan", "-version"], cwd=bare, capture_output=True, text=True)
        if done.returncode != 1 or f"@soasme/{target}@{main_package['version']}" not in done.stderr or done.stdout:
            failed.append(f"no platform package: {done.returncode} {done.stdout!r} {done.stderr!r}")
    for line in failed:
        print("FAIL", line)
    print(f"npm command line           {len(cases) + 1 - len(failed)}/{len(cases) + 1}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
