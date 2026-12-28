"""The npm command line package runs the release binary as it is.

usage: npm_cli.py DIST

Stages the package from DIST's archives (npm/stage.py), packs it, installs it
into a scratch prefix, and compares it with the binary it carries: -version,
a check that ends in a violation, and a spec read from standard input."""
import platform
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MODEL = "---- MODULE D ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 3\n====\n"


def run(command, cwd, stdin=""):
    done = subprocess.run(command, cwd=cwd, input=stdin, capture_output=True, text=True, timeout=300)
    # the two lines of a report that differ between any two runs
    lines = [l for l in done.stdout.splitlines() if not l.startswith(("Starting...", "Finished in", "Running "))
             and " at (" not in l]
    return done.returncode, lines


def main(dist):
    npm = shutil.which("npm")
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp).resolve()
        package = tmp / "package"
        subprocess.run([sys.executable, str(ROOT / "npm" / "stage.py"), dist, str(package), "--some"], check=True)
        subprocess.run([npm, "pack", "--silent", str(package)], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
        tarball = next(tmp.glob("*.tgz"))
        prefix = tmp / "prefix"
        subprocess.run([npm, "install", "--silent", "--no-audit", "--no-fund", "--prefix", str(prefix), str(tarball)],
                       cwd=tmp, check=True)
        installed = prefix / "node_modules" / ".bin" / ("manyan.cmd" if platform.system() == "Windows" else "manyan")
        system = {"Linux": "linux", "Darwin": "macos", "Windows": "windows"}[platform.system()]
        arch = "arm64" if platform.machine().lower() in ("arm64", "aarch64") and system != "windows" else "x86_64"
        native = prefix / "node_modules" / "@soasme" / "manyan-cli" / "bin" / f"{system}-{arch}" / (
            "manyan.exe" if system == "windows" else "manyan")
        (tmp / "D.tla").write_text(MODEL)
        (tmp / "D.cfg").write_text("INIT Init\nNEXT Next\nINVARIANT Inv\n")
        failed = []
        for args, stdin, status in ((["-version"], "", None), (["D"], "", 12), (["-lint", "/dev/stdin"], MODEL, None)):
            if "/dev/stdin" in args and system == "windows":
                continue
            ours, theirs = run([str(installed), *args], tmp, stdin), run([str(native), *args], tmp, stdin)
            if ours != theirs or (status is not None and ours[0] != status):
                failed.append(f"{args}: {ours}\n  the binary: {theirs}")
    for line in failed:
        print("FAIL", line)
    print(f"npm command line           {3 - len(failed)}/3")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
