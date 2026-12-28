---- MODULE PrunedBad ----
\* open: Both
\* As Pruned, the sum wrong.
EXTENDS PrunedThms, PrunedA, PrunedC, TLAPS
THEOREM Both == Double(2) + Triple(1) = 8
  BY DEF Double, Triple
====
