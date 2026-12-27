#!/bin/bash
# pk.sh K  : Peterson (3M step cap) with grind cap K
export PATH=/tmp/lean/lean-4.34.0-linux/bin:$PATH LEAN_PATH=/home/user/manyan/.lake/build/lib/lean
K=$1
TLA_GRIND_LOG=1 TLA_GRIND_K=$K python3 /tmp/w/run.py 3000 /tmp/w/P3.k$K.out /tmp/w/P3.k$K.err lean -M 8192 -DElab.async=false /tmp/w/P3.lean > /tmp/w/P3.k$K.res
