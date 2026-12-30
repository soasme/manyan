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

# safecc believes a "safe_c legacy" header without checking it: manyan.h alone
# may be one (#1919).
if grep -rlE 'pragma +clang +safe_c +legacy' --include='*.h' --include='*.c' . --exclude-dir=.obj | grep -vx './manyan.h'; then
    echo "check.sh: safe_c legacy outside manyan.h" >&2
    exit 1
fi

# safecc stops at the errors of one stage, before the later checks: a short list
# of errors is not all of them. Every configuration runs, and any error fails.
failed=0
check() {
    echo "safecc $file $*"
    "$safecc" -fsyntax-only -fsafe-c-bounds=proven -std=c11 -ferror-limit=0 "$@" "$file" || failed=1
}
check
# What a MANYAN_DEPS build adds: needs libcurl's and libarchive's headers.
check -DMANYAN_DEPS
for os in _WIN32 __APPLE__; do
    if grep -q "^$os $file\$" tests/safec/hand-reviewed.txt; then
        echo "$file as $os: left to review by hand"
    else
        check "-D$os"
    fi
done

[ "$failed" = 0 ] || { echo "check.sh: safecc failed" >&2; exit 1; }

object=$(mktemp)
trap 'rm -f "$object"' EXIT
for cc in gcc clang; do
    echo "$cc $file"
    "$cc" -std=c11 -Wall -Wextra -Wpedantic -Werror -O2 -c "$file" -o "$object"
done
