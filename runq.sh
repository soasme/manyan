#!/bin/bash
k=$1
cd /home/user/manyan
export PATH=/tmp/lean/lean-4.34.0-linux/bin:$PATH LEAN_PATH=$PWD/.lake/build/lib/lean
S=$(date +%s)
nice timeout 1200 lake env lean /tmp/out/LP_prof_$k.lean > /tmp/out/LP_prof_$k.out 2>&1 &
W=$!; mx=0
while kill -0 $W 2>/dev/null; do
  for p in $(pgrep -f "^lean /tmp/out/LP_prof_$k.lean|/lean /tmp/out/LP_prof_$k.lean"); do
    r=$(awk '/VmHWM/{print $2}' /proc/$p/status 2>/dev/null); [ -n "$r" ] && [ "$r" -gt "$mx" ] && mx=$r
  done; sleep 2
done
wait $W; rc=$?
echo $rc > /tmp/out/LP_prof_$k.rc
printf "wall_s %d\nmax_rss_kb %d\n" $(( $(date +%s)-S )) $mx > /tmp/out/LP_prof_$k.time
