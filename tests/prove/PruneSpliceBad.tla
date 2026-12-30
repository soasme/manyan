---- MODULE PruneSpliceBad ----
\* open: Zeroed
\* As PruneSplice, a false claim: it stays open.
EXTENDS SpliceX, PruneSpliceThms, TLAPS
Start == v = 0
THEOREM Zeroed == Init => ~C!Zero
  BY DEF Init, C!Zero, Start, ZeroOf
====
