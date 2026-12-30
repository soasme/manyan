"""TLC's jar, assembled as its release's jar is from parts at fixed URLs.

usage: tla_jar.py OUT URL[|URL...]=SHA256...

Fetches each part from the first of its URLs that serves the bytes of its
SHA-256, refuses a part that none of them does, and writes
their entries into OUT in order, the first of a name kept: TLC's own jar
first, so its manifest and classes win over the libraries'. The libraries'
signatures go, which the merged jar would fail.
"""
import hashlib
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

out, parts = sys.argv[1], sys.argv[2:]
seen = set()
with tempfile.TemporaryDirectory() as d, zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as o:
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
