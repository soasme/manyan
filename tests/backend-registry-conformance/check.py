"""Checks the registry at BASE (a URL ending in /) against
docs/backend-registry.md: registry.json parses and has a known format; each
entry has its members and a sha256 of 64 lowercase hex; each url serves bytes
with that digest, and an archive's layout is safe and holds the entry's path.

--sample N fetches N files, --since FILE only those of entries FILE (an older
registry.json) does not have; the rest are still checked as entries. An entry
of a format or target this page does not name is skipped, as a client does.
A private registry's password comes from MANYAN_BACKENDS_AUTH_<HOST>.
"""
import argparse
import base64
import hashlib
import json
import os
import random
import re
import sys
import tarfile
import tempfile
import urllib.parse
import urllib.request

FORMATS = ("tar.gz", "binary", "file")
TARGETS = ("linux-x86_64", "linux-arm64", "macos-arm64", "macos-x86_64", "any")


class SameHost(urllib.request.HTTPRedirectHandler):
    """The password goes to the registry's own host only."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        if new and origin(newurl) != origin(req.full_url):
            new.remove_header("Authorization")
        return new


def origin(url):
    u = urllib.parse.urlsplit(url)
    return u.scheme, u.netloc


def fetch(url, base, to):
    request = urllib.request.Request(url, headers={"User-Agent": "registry-conformance"})
    host = origin(base)[1]
    auth = os.environ.get("MANYAN_BACKENDS_AUTH_" + re.sub(r"[.\-:]", "_", host).upper())
    if auth and origin(url) == origin(base) and origin(url)[0] == "https":
        request.add_unredirected_header("Authorization", "Basic " + base64.b64encode(auth.encode()).decode())
    digest = hashlib.sha256()
    with urllib.request.build_opener(SameHost).open(request, timeout=300) as r, open(to, "wb") as f:
        while chunk := r.read(1 << 20):
            digest.update(chunk)
            f.write(chunk)
    return digest.hexdigest()


def inside(path):
    return bool(path) and not path.startswith("/") and ".." not in path.split("/")


def members(e):
    """What is wrong with the entry's members."""
    wrong = [f"no {k}" for k in ("checker", "version", "target", "url", "sha256", "format") if not isinstance(e.get(k), str)]
    if wrong:
        return wrong
    if not re.fullmatch(r"[0-9a-f]{64}", e["sha256"]):
        wrong.append("sha256 is not 64 lowercase hex")
    if e["format"] == "tar.gz" and not inside(e.get("path")):
        wrong.append("a tar.gz needs a path inside it")
    if e["format"] != "tar.gz" and e.get("path"):
        wrong.append(f"the path of a {e['format']} is empty")
    run = e.get("run")
    if run is not None and not (isinstance(run, list) and all(isinstance(a, str) for a in run)):
        wrong.append("run is not a list of strings")
    if e["format"] == "file" and not run:
        wrong.append("a file needs a run")
    requires = e.get("requires", [])
    if not (isinstance(requires, list) and all(isinstance(a, str) for a in requires)):
        wrong.append("requires is not a list of names")
    elif not all(re.fullmatch(r"[A-Za-z0-9_+][A-Za-z0-9._+-]*(>=\d+(\.\d+)*)?", a) for a in requires):
        wrong.append("requires has what is not NAME or NAME>=VERSION")
    if "glibc" in e and not re.fullmatch(r"\d+(\.\d+)+", str(e["glibc"])):
        wrong.append("glibc is not a version")
    return wrong


def layout(file, path):
    """What is wrong with the archive's layout."""
    wrong, found = [], False
    with tarfile.open(file, "r:gz") as t:
        for m in t:
            name = m.name[2:] if m.name.startswith("./") else m.name
            if name.startswith("/") or ".." in name.split("/"):
                wrong.append(f"entry {m.name!r} leaves the archive")
            if not (m.isfile() or m.isdir() or m.issym() or m.islnk()):
                wrong.append(f"entry {m.name!r} is not a file, directory or link")
            if m.issym() or m.islnk():
                to = os.path.normpath(os.path.join(os.path.dirname(name) if m.issym() else "", m.linkname))
                if to.startswith("/") or to.split("/")[0] == "..":
                    wrong.append(f"link {m.name!r} leads outside")
            found |= name == path and not m.isdir()
    if not found:
        wrong.append(f"path {path!r} is not a file of the archive")
    return wrong


def main():
    p = argparse.ArgumentParser()
    p.add_argument("base")
    p.add_argument("--sample", type=int)
    p.add_argument("--since")
    args = p.parse_args()
    if not args.base.endswith("/"):
        sys.exit("conformance: a base URL ends in /")
    with tempfile.TemporaryDirectory() as tmp:
        to = os.path.join(tmp, "download")
        fetch(args.base + "registry.json", args.base, to)
        with open(to, "rb") as f:
            registry = json.load(f)
        fmt = registry.get("format")
        if type(fmt) is not int or fmt != 1:
            sys.exit(f"conformance: format {fmt!r}, not 1")
        failures, files, skipped = [], {}, 0
        for i, e in enumerate(registry["artifacts"]):
            if isinstance(e.get("format"), str) and isinstance(e.get("target"), str) and (e["format"] not in FORMATS or e["target"] not in TARGETS):
                skipped += 1
                continue
            wrong = members(e)
            failures += [f"entry {i} ({e.get('checker')} {e.get('version')}): {w}" for w in wrong]
            if not wrong:
                files.setdefault((urllib.parse.urljoin(args.base, e["url"]), e["sha256"]), (e["format"], e.get("path")))
        for name, version in registry.get("latest", {}).items():
            if not any(e.get("checker") == name and e.get("version") == version for e in registry["artifacts"]):
                failures.append(f"latest: {name} {version} is not listed")
        todo = list(files)
        if args.since:
            with open(args.since, "rb") as f:
                old = {e.get("sha256") for e in json.load(f)["artifacts"]}
            todo = [k for k in todo if k[1] not in old]
        if args.sample is not None and args.sample < len(todo):
            todo = random.sample(todo, args.sample)
        for url, sha in todo:
            fmt, path = files[url, sha]
            try:
                got = fetch(url, args.base, to)
                if got != sha:
                    failures.append(f"{url}: SHA-256 {got}, not {sha}")
                elif fmt == "tar.gz":
                    failures += [f"{url}: {w}" for w in layout(to, path)]
            except (OSError, tarfile.TarError) as error:
                failures.append(f"{url}: {error}")
            finally:
                if os.path.exists(to):
                    os.remove(to)
    for failure in failures:
        print("FAIL", failure)
    print(f"conformance: {len(registry['artifacts'])} entries, {len(todo)} of {len(files)} files fetched, {skipped} skipped, {len(failures)} failures")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
