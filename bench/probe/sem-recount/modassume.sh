#!/bin/bash
# usage: modassume.sh DEFS ASSUME : a module with the definitions DEFS and one ASSUME; prints model and proof verdict.
# Rows 19 and 43 of recount2.md: e.g. modassume.sh 'F(S) == 3 \in S' 'F(Nat)'
S=/home/user/manyan/.lake/build/bin/manyan-sem
d=$(mktemp -d /tmp/ma.XXXXXX)
printf -- '---- MODULE R ----\nEXTENDS Naturals, Integers\n%s\nASSUME %s\n====\n' "$1" "$2" > $d/R.tla; : > $d/R.cfg
echo "$2 | $($S model $d/R.tla $d/R.cfg 2>&1|head -1|cut -c1-70) | $($S proof $d/R.tla $d/R.cfg 2>&1|head -1|cut -c1-100)"
rm -rf $d
