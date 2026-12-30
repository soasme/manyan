#!/bin/sh
# Counts safecc's errors in manyan-cli.c, without and with -DMANYAN_DEPS
# (#1603), on a Linux x86-64 box with apt. It fetches the safecc that
# .github/workflows/safec.yml pins, and the headers MANYAN_DEPS needs, into
# .obj/safec/: nothing is installed and no root is needed.
#
# usage: tests/safec/count.sh       the errors go to .obj/safec/errors*.txt
set -eu
cd "$(dirname "$0")/../.."
kit=$PWD/.obj/safec
pin() { sed -n "s/^ *$1: \([^ ]*\).*/\1/p" .github/workflows/safec.yml; }
version=$(pin SAFEC)
safecc=$kit/$version/safe-c-linux-x86_64/bin/safecc
headers=$kit/root/usr/include

if [ ! -x "$safecc" ]; then
    mkdir -p "$kit/$version"
    curl -sSfL --retry 3 -o "$kit/$version/safe-c.tar.gz" \
        "https://github.com/safe-c-project/safe-c/releases/download/$version/safe-c-linux-x86_64.tar.gz"
    echo "$(pin SHA256)  $kit/$version/safe-c.tar.gz" | sha256sum -c -
    tar -xzf "$kit/$version/safe-c.tar.gz" -C "$kit/$version"
    rm "$kit/$version/safe-c.tar.gz"
fi
if [ ! -f "$headers/x86_64-linux-gnu/curl/curl.h" ]; then
    mkdir -p "$kit/debs" "$kit/root"
    (cd "$kit/debs" && apt-get download libcurl4-openssl-dev libarchive-dev zlib1g-dev libssl-dev)
    for deb in "$kit"/debs/*.deb; do dpkg -x "$deb" "$kit/root"; done
fi

count() {
    out=$1
    shift
    "$safecc" -fsyntax-only -fsafe-c-bounds=proven -std=c11 -ferror-limit=0 \
        -include manyan-safec.h "$@" manyan-cli.c > "$kit/$out" 2>&1 || true
    tail -1 "$kit/$out"
}
count errors.txt
count errors-deps.txt -DMANYAN_DEPS -isystem "$headers" -isystem "$headers/x86_64-linux-gnu"
