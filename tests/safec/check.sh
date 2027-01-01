#!/bin/sh
# safe-c's check of manyan-comp.c, and of a stub for manyan-cli.c until it is
# written for it (#1543): safecc proves their memory safety, also as _WIN32
# and __APPLE__ see them unless hand-reviewed.txt says it cannot, and gcc and
# clang build them without a warning, so that the annotations cost them
# nothing.
#
# usage: check.sh SAFECC
set -eu
safecc=$1
cd "$(dirname "$0")/../.."
# manyan-cli.c is not safe-c's yet (#1603): the stub stands for it until every
# error is gone.
object=$(mktemp)
trap 'rm -f "$object"' EXIT
for file in manyan-comp.c tests/safec/stub.c; do
    check() { "$safecc" -fsyntax-only -fsafe-c-bounds=proven -std=c11 "$@" "$file"; }
    echo "safecc $file"
    check
    for os in _WIN32 __APPLE__; do
        if grep -q "^$os $file\$" tests/safec/hand-reviewed.txt; then
            echo "$file as $os: left to review by hand"
        else
            echo "safecc $file -D$os"
            check "-D$os"
        fi
    done
    for cc in gcc clang; do
        echo "$cc $file"
        "$cc" -std=c11 -Wall -Wextra -Wpedantic -Werror -O2 -c "$file" -o "$object"
    done
done
