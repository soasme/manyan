"""TLC's jar, assembled as its release's jar is from parts at fixed URLs.

usage: tla_jar.py OUT REV URL[|URL...]=SHA256...

Does nothing if OUT is there and its manifest names the commit REV; else it
fetches each part from the first of its URLs that serves the bytes of its
SHA-256, refuses a part that none of them does, and writes
their entries into OUT in order, the first of a name kept: TLC's own jar
first, so its manifest and classes win over the libraries'. The libraries'
signatures go, which the merged jar would fail. A jar it cannot make at REV
leaves OUT as it was.
"""
import hashlib
import os
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

def revision(jar):
    try:
        with zipfile.ZipFile(jar) as j:
            lines = j.read("META-INF/MANIFEST.MF").decode().splitlines()
    except (OSError, KeyError, zipfile.BadZipFile):
        return None
    return next((v for k, _, v in (line.partition(": ") for line in lines) if k == "X-Git-Revision"), None)


out, rev, parts = sys.argv[1], sys.argv[2], sys.argv[3:]
if revision(out) == rev:
    sys.exit()
tmp = f"{out}.{os.getpid()}.tmp"
try:
    seen = set()
    with tempfile.TemporaryDirectory() as d, zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED) as o:
        for n, part in enumerate(parts):
            urls, sha = part.rsplit("=", 1)
            path = Path(d) / str(n)
            failed = []
            for url in urls.split("|"):
                # Many CI jobs fetch at once, and the hosts answer some with a 503.
                fetch = ["curl", "-fsSL", "--retry", "5", "--retry-all-errors", "-o", str(path), url]
                if subprocess.run(fetch).returncode:
                    failed.append(f"{url}: not downloaded")
                    continue
                got = hashlib.sha256(path.read_bytes()).hexdigest()
                if got == sha:
                    break
                failed.append(f"{url}: SHA-256 {got}, not the pinned {sha}")
            else:
                sys.exit("tla_jar.py: " + "; ".join(failed))
            with zipfile.ZipFile(path) as j:
                for i in j.infolist():
                    if i.filename in seen or i.filename.endswith((".SF", ".RSA", ".DSA")):
                        continue
                    seen.add(i.filename)
                    o.writestr(i, j.read(i))
    if revision(tmp) != rev:
        sys.exit(f"tla_jar.py: the parts make a jar of commit {revision(tmp)}, not the pinned {rev}")
    os.replace(tmp, out)
finally:
    Path(tmp).unlink(missing_ok=True)
