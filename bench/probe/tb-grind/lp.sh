#!/bin/bash
# lp.sh TAG K [file]: LamportMutex_proofs with profiler, grind cap K
export PATH=/tmp/lean/lean-4.34.0-linux/bin:$PATH LEAN_PATH=/home/user/manyan/.lake/build/lib/lean
TAG=$1; K=$2; F=${3:-/tmp/w/LP.lean}
TLA_GRIND_LOG=1 TLA_GRIND_K=$K python3 /tmp/w/run.py 3000 /tmp/w/LP.$TAG.out /tmp/w/LP.$TAG.err lean -M 8192 -DElab.async=false -Dtrace.profiler=true -Dtrace.profiler.threshold=2000 $F > /tmp/w/LP.$TAG.res
