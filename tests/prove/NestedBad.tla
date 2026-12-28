---- MODULE NestedBad ----
\* open: Same_11_rest
\* A `SUFFICES` too strong: its own proof closes, the `QED` of the steps after
\* it stays open.
EXTENDS TLAPS

THEOREM Same == ASSUME NEW S, NEW x \in S PROVE x \in S
<1>1. SUFFICES \A y \in S : y = x
  <2>1. QED
    OBVIOUS
<1>2. QED
  OBVIOUS
====
