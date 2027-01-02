#!/bin/sh
# buildolean.sh DIR : clean .lake, then slean's full build that also leaves .olean files (`lake build --olean`)
export PATH=/home/user/dl/tc/slean/slean-4.34.1-slean.1.31.0-linux/bin:$PATH
cd "$1" && rm -rf .lake
python3 "$(dirname "$0")/measure.py" "slean full-build --olean" lake build --olean Manyanlib.Ref.Audit Manyanlib manyan-sem
