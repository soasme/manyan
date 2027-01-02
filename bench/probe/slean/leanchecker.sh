#!/bin/sh
# leanchecker.sh DIR : stock Lean's leanchecker on the .olean files in DIR/.lake (DIR built by `lake build --olean` with slean)
. "$(dirname "$0")/env.sh" stock; cd "$1"
python3 "$(dirname "$0")/measure.py" "stock leanchecker" sh -c 'lake env leanchecker Manyanlib.Ref.Audit && lake env leanchecker Manyanlib'
