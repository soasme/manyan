---- MODULE KindsLoc ----
\* A claim reaches a LOCAL operator of another module through the mangled name its caller names:
\* F needs a set for its parameter, as in the module it is of.
EXTENDS Naturals, KindsLocLib
ASSUME G = 1
====
