---- MODULE PointwiseVarBad ----
\* open: Same
\* Plus(x) is Plus(2) of x = 1 at no state: x and 2 are not alike where Plus is applied.
EXTENDS Integers, TLAPS
VARIABLE x
Plus(a) == a + x
THEOREM Same == (x = 1) => (Plus(x) = Plus(2))
  OBVIOUS
====
