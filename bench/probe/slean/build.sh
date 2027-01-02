#!/bin/sh
# build.sh stock|slean DIR : clean .lake, then the full build of Makefile's check-kernel and $(SEM)
. "$(dirname "$0")/env.sh" "$1"; M="python3 $(dirname "$0")/measure.py"
cd "$2" && rm -rf .lake
$M "$1 full-build" lake build Manyanlib.Ref.Audit Manyanlib manyan-sem
