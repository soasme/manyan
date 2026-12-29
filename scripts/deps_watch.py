#!/usr/bin/env python3
"""Opens an issue for each new upstream release of a library deps/build.sh pins
(upstream-pins.yml runs it daily), with the advisories OSV lists for the pinned
version. It reports only: it edits no pin.

    python3 scripts/deps_watch.py [-n]

-n prints what it would report and opens nothing. Without it, it needs gh and
GH_TOKEN. A version deps/build.sh pins and this does not watch is an error.
"""
import json
import re
import subprocess
import sys
import urllib.request
from pathlib import Path

BUILD = Path(__file__).resolve().parent.parent / "deps" / "build.sh"
LABEL = "deps-pin"
CA_PAGE = "https://curl.se/docs/caextract.html"

# build.sh's variable: the library, its repository, and its release tags. A
# tag's groups, joined by ".", are the version. OpenSSL is watched along the
# pinned LTS line alone: a new line is a choice, not an update.
LIBRARIES = {
    "ZLIB": ("zlib", "madler/zlib", r"v(\d+(?:\.\d+)+)"),
    "OPENSSL": ("OpenSSL", "openssl/openssl", r"openssl-({line}\.\d+)"),
    "CURL": ("curl", "curl/curl", r"curl-(\d+)_(\d+)_(\d+)"),
    "LIBARCHIVE": ("libarchive", "libarchive/libarchive", r"v(\d+\.\d+\.\d+)"),
    "CARES": ("c-ares", "c-ares/c-ares", r"v(\d+\.\d+\.\d+)"),
}


def run(*argv):
    return subprocess.run(argv, check=True, capture_output=True, text=True).stdout


def fetch(url, body=None):
    request = urllib.request.Request(url, body, {"User-Agent": "deps-watch"})
    with urllib.request.urlopen(request, timeout=60) as response:
        return response.read().decode()


def pins():
    found = dict(re.findall(r"^([A-Z][A-Z0-9]*)=([0-9a-f][0-9a-f.-]*)(?:\s|$)",
                            BUILD.read_text(), re.M))
    unwatched = sorted(set(found) - set(LIBRARIES) - {"CACERT"})
    missing = sorted((set(LIBRARIES) | {"CACERT"}) - set(found))
    if unwatched or missing:
        sys.exit(f"{BUILD}: pinned and not watched: {unwatched}; watched and not pinned: {missing}")
    return found


def number(version):
    return tuple(int(n) for n in version.split("."))


def releases(repository, pattern):
    """Each release tag's version: (tag, the commit it names)."""
    found = {}
    out = run("git", "ls-remote", "--tags", f"https://github.com/{repository}")
    for line in out.splitlines():
        commit, ref = line.split("\t")
        tag = ref[len("refs/tags/"):]
        peeled = tag.endswith("^{}")  # an annotated tag's commit, after the tag
        tag = tag.removesuffix("^{}")
        m = re.fullmatch(pattern, tag)
        if m and (peeled or ".".join(m.groups()) not in found):
            found[".".join(m.groups())] = (tag, commit)
    return found


def advisories(commit):
    """What OSV lists as affecting commit, a line each."""
    answer = json.loads(fetch("https://api.osv.dev/v1/query", json.dumps({"commit": commit}).encode()))
    lines = []
    for v in answer.get("vulns", []):
        text = v.get("summary") or v.get("details", "").split("\n")[0][:200]
        lines.append(f"- [{v['id']}](https://osv.dev/vulnerability/{v['id']}) {text}".rstrip())
    return lines


def reports(pinned):
    """(title, body) for each pin upstream has passed."""
    for variable, (name, repository, pattern) in LIBRARIES.items():
        old = pinned[variable]
        found = releases(repository, pattern.replace("{line}", re.escape(old.rsplit(".", 1)[0])))
        if not found or old not in found:
            sys.exit(f"{repository}: no release tag for the pinned {name} {old}")
        new = max(found, key=number)
        if number(new) <= number(old):
            continue
        listed = advisories(found[old][1])
        yield (f"deps: {name} {new} is out",
               f"`deps/build.sh` pins {name} {old}; upstream has released {new}: "
               f"https://github.com/{repository}/releases/tag/{found[new][0]}\n\n"
               + (f"OSV lists these against {old} (whether manyan reaches the code is not checked):\n\n"
                  + "\n".join(listed) if listed else f"OSV lists no advisory against {old}.")
               + "\n\nThis report edits nothing.")
    dates = re.findall(r"cacert-(\d{4}-\d\d-\d\d)\.pem", fetch(CA_PAGE))
    if not dates:
        sys.exit(f"{CA_PAGE}: no cacert-DATE.pem")
    if max(dates) > pinned["CACERT"]:
        yield (f"deps: cacert.pem {max(dates)} is out",
               f"`deps/build.sh` pins Mozilla's roots of {pinned['CACERT']}; {CA_PAGE} has "
               f"{max(dates)}.\n\nThis report edits nothing.")


def main(args):
    if args not in ([], ["-n"]):
        sys.exit(__doc__)
    found = list(reports(pins()))
    if not found:
        print("The pins match upstream.")
        return
    if args:
        for title, body in found:
            print(f"== {title}\n{body}\n")
        return
    # a closed issue still counts: a release is reported once
    seen = {i["title"] for i in json.loads(run(
        "gh", "issue", "list", "--label", LABEL, "--state", "all", "--limit", "1000", "--json", "title"))}
    subprocess.run(["gh", "label", "create", LABEL, "--color", "fbca04",
                    "--description", "A library deps/build.sh pins has a new release"],
                   capture_output=True)  # fails when it exists
    for title, body in found:
        if title in seen:
            print(f"already reported: {title}")
        else:
            print(run("gh", "issue", "create", "--label", LABEL, "--title", title, "--body", body).strip())


if __name__ == "__main__":
    main(sys.argv[1:])
