---- MODULE PointwiseVar ----
\* open:
\* An operator that reads a variable (Plus reads x) still reads its argument where it is applied: with
\* x = 1, Plus(x) is Plus(1) at the state, Plus not unfolded.
EXTENDS Integers, TLAPS
VARIABLE x
Plus(a) == a + x
THEOREM Same == (x = 1) => (Plus(x) = Plus(1))
  OBVIOUS
====
