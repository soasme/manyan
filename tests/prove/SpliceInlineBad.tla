---- MODULE SpliceInlineBad ----
\* open: Both
\* A false claim of SpliceInline stays open.
EXTENDS SpliceX, InlineA, InlineB, TLAPS
Start == v = 0
THEOREM Both == Init => C!Zero /\ Start /\ Low + High = 8
  BY DEF Init, C!Zero, Start, ZeroOf, Low, High, Two, Double
====
