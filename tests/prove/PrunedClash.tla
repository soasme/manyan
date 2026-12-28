---- MODULE PrunedClash ----
\* rejects: Kept, which PrunedClashThms declares and has from INSTANCE PrunedK
\* The module whose LOCAL INSTANCE is left out is checked first, as SANY checks it.
EXTENDS PrunedClashThms, PrunedA, PrunedC, TLAPS
THEOREM One == Double(1) = 2
  BY DEF Double
====
