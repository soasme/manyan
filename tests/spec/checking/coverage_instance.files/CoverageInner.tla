---- MODULE CoverageInner ----
EXTENDS Naturals
CONSTANT K
VARIABLE z
Step == z < K + 2 /\ z' = z + 1
====
