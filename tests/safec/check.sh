#!/bin/sh
# safe-c's check of manyan-cli.c (#1603): safecc proves its memory safety, also
# as _WIN32 and __APPLE__ see it unless hand-reviewed.txt says it cannot, and
# gcc and clang build it without a warning, so that the annotations cost them
# nothing.
#
# No bounds finding is allowed. The ownership, borrow and thread findings not
# yet fixed are listed in baseline.txt, which may only shrink: a finding that
# is not listed fails, and so does a listed one that is gone, until the list is
# lowered (--update). The count of __unsafe in each file is listed there too.
#
# usage: check.sh SAFECC [--update]
set -eu
safecc=$1
update=${2-}
cd "$(dirname "$0")/../.."
file=manyan-cli.c
baseline=tests/safec/baseline.txt

# safecc believes a "safe_c legacy" header without checking it: manyan.h alone
# may be one (#1919).
if grep -rlE 'pragma +clang +safe_c +legacy' --include='*.h' --include='*.c' --exclude-dir=.obj . | grep -vx './manyan.h'; then
    echo "check.sh: safe_c legacy outside manyan.h" >&2
    exit 1
fi

out=$(mktemp) found=$(mktemp) object=$(mktemp)
trap 'rm -f "$out" "$found" "$object"' EXIT

# Each finding as "CONFIG FILE: MESSAGE": line numbers move with every edit.
# safecc stops at the errors of one stage, before the later checks, so a short
# list of errors is not all of them: hence the exact comparison below.
check() {
    echo "safecc $file $*"
    status=0
    "$safecc" -fsyntax-only -fsafe-c-bounds=proven -std=c11 -ferror-limit=0 "$@" "$file" > "$out" 2>&1 || status=$?
    if [ "$status" != 0 ] && ! grep -q 'error:' "$out"; then
        cat "$out" >&2
        echo "check.sh: safecc failed without a finding" >&2
        exit 1
    fi
    if grep -q 'stopped the ownership check' "$out"; then
        cat "$out" >&2
        echo "check.sh: safecc stopped before the ownership check: fix these errors first" >&2
        exit 1
    fi
    sed -n "s|^\(\./\)\{0,1\}\([^:]*\):[0-9]*:[0-9]*: \(fatal \)\{0,1\}error: |${1:-default} \2: |p" "$out" >> "$found"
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

# __unsafe lifts the checks where it stands: its uses may only go down too.
for source in $file deps/*.h; do
    n=$(grep -ow __unsafe "$source" | wc -l)
    [ "$n" = 0 ] || echo "__unsafe in $source: $((n))" >> "$found"
done
LC_ALL=C sort -o "$found" "$found"
# The bounds and null findings, which are all fixed: none may be listed.
if grep -E "Safe C cannot prove|nullable pointer" "$found"; then
    echo "check.sh: bounds findings" >&2
    exit 1
fi
if [ "$update" = --update ]; then
    cp "$found" "$baseline"
elif ! diff "$baseline" "$found"; then
    echo "check.sh: findings differ from $baseline (< gone, > new); see its header in check.sh" >&2
    exit 1
fi
echo "$(grep -vc '^__unsafe ' "$baseline") findings in $baseline"

for cc in gcc clang; do
    echo "$cc $file"
    "$cc" -std=c11 -Wall -Wextra -Wpedantic -Werror -O2 -c "$file" -o "$object"
done
