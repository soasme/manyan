---- MODULE ksubset_not_int ----
\* kSubset's first argument is an integer, asked before the second (#1015).
EXTENDS Integers, FiniteSetsExt, TLC
VARIABLE x
Init == x = 0
Next == x' = kSubset("a", <<>>)
====
INIT Init
NEXT Next
