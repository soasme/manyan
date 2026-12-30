#!/bin/sh
# safe-c's check of manyan-cli.c (#1603): safecc proves its memory safety, also as _WIN32 and __APPLE__ see it unless
# hand-reviewed.txt says it cannot, and gcc and clang build it without a
# warning, so that the annotations cost them nothing.
#
# usage: check.sh SAFECC
set -eu
safecc=$1
cd "$(dirname "$0")/../.."
file=manyan-cli.c

check() { "$safecc" -fsyntax-only -fsafe-c-bounds=proven -std=c11 "$@" "$file"; }
echo "safecc $file"
check
# What a MANYAN_DEPS build adds: needs libcurl's and libarchive's headers.
echo "safecc $file -DMANYAN_DEPS"
check -DMANYAN_DEPS
for os in _WIN32 __APPLE__; do
    if grep -q "^$os $file\$" tests/safec/hand-reviewed.txt; then
        echo "$file as $os: left to review by hand"
    else
        echo "safecc $file -D$os"
        check "-D$os"
    fi
done

object=$(mktemp)
trap 'rm -f "$object"' EXIT
for cc in gcc clang; do
    echo "$cc $file"
    "$cc" -std=c11 -Wall -Wextra -Wpedantic -Werror -O2 -c "$file" -o "$object"
done
