#!/bin/bash
# sweep.sh stock|slean OUT : the smallest maxHeartbeats (by bisection in [1, 4000000]) at which `ctl` of Heartbeats.lean passes
set -- "$1" "$2"; . "$(dirname "$0")/../env.sh"; D=$(dirname "$0"); lo=1; hi=4000000
try() { { cat $D/header.lean; sed '/^set_option maxHeartbeats 200 in$/,/^$/d; s/maxHeartbeats 4000000/maxHeartbeats '$1'/; /^#assert_axioms/d' $D/Heartbeats.lean; } > "$2.lean"
  env -u GH_TOKEN -u GITHUB_TOKEN lean "$2.lean" > "$2.log" 2>&1; }
while [ $((hi - lo)) -gt 1 ]; do mid=$(((lo + hi) / 2)); if try $mid "$2"; then hi=$mid; else lo=$mid; fi; done
echo "$1 passes at $hi, fails at $lo" | tee "$2.txt"
