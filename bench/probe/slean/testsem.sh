#!/bin/sh
# testsem.sh stock|slean DIR : clean .lake, then `make test-sem` with that toolchain first on PATH
. "$(dirname "$0")/env.sh" "$1"; cd "$2" && rm -rf .lake
python3 "$(dirname "$0")/measure.py" "$1 make-test-sem" make test-sem
