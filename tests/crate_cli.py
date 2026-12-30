"""The manyan-cli crate runs the release binary as it is.

usage: crate_cli.py DIST

Installs the crate with DIST's checksums, as the release writes them, has it
take the archive from DIST, and compares it with the binary it unpacked; then
a changed archive must be refused."""
import hashlib
import os
import platform
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from npm_cli import MODEL, ROOT, missing, run
import tmpdirs  # noqa: E402,F401  (#1744)


def main(dist):
    dist = Path(dist).resolve()
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        tmp = Path(tmp).resolve()
        crates = tmp / "crates"
        shutil.copytree(ROOT / "crates", crates, ignore=shutil.ignore_patterns("target", "manyan", "manyan-sys"))
        workspace = (crates / "Cargo.toml").read_text().replace('members = ["manyan-sys", "manyan", "manyan-cli"]',
                                                               'members = ["manyan-cli"]')
        (crates / "Cargo.toml").write_text("".join(l for l in workspace.splitlines(True) if not l.startswith("manyan-sys =")))
        shutil.copy(ROOT / "LICENSE", crates / "manyan-cli" / "LICENSE")
        archives = sorted(p for p in dist.iterdir() if p.name.endswith((".tar.gz", ".zip")))
        (crates / "manyan-cli" / "SHA256SUMS").write_text(
            "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n" for p in archives), newline="\n")
        prefix = tmp / "prefix"
        subprocess.run(["cargo", "install", "--quiet", "--path", str(crates / "manyan-cli"), "--root", str(prefix),
                        "--target-dir", str(tmp / "target")], check=True)
        windows = platform.system() == "Windows"
        installed = prefix / "bin" / ("manyan.exe" if windows else "manyan")
        os.environ.update(MANYAN_CLI_DIST=str(dist), MANYAN_CLI_CACHE=str(tmp / "cache"))
        (tmp / "D.tla").write_text(MODEL)
        (tmp / "D.cfg").write_text("INIT Init\nNEXT Next\nINVARIANT Inv\n")
        ours = [run([str(installed), "-version"], tmp), run([str(installed), "D"], tmp)]
        native = next((tmp / "cache").glob(f"*/{installed.name}"))
        theirs = [run([str(native), "-version"], tmp), run([str(native), "D"], tmp)]
        failed = [] if ours == theirs and ours[1][0] == 12 else [f"{ours}\n  the binary: {theirs}"]
        if absent := missing(dist, native.parent):
            sys.exit(f"manyan-cli crate: not beside the binary: {absent}")

        other = tmp / "other"
        shutil.copytree(dist, other)
        for p in other.iterdir():
            p.write_bytes(p.read_bytes() + b"x")
        os.environ.update(MANYAN_CLI_DIST=str(other), MANYAN_CLI_CACHE=str(tmp / "cache2"))
        done = subprocess.run([str(installed), "-version"], cwd=tmp, capture_output=True, text=True)
        if done.returncode != 1 or "SHA-256" not in done.stderr or list((tmp / "cache2").glob("**/manyan*")):
            failed.append(f"a changed archive: exit {done.returncode}: {done.stderr}")
    for line in failed:
        print("FAIL", line)
    print(f"manyan-cli crate           {2 - len(failed)}/2")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
