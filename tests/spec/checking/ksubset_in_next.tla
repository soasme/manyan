---- MODULE ksubset_in_next ----
\* Met in Next, kSubset's argument error lists no position inside FiniteSetsExt.
EXTENDS Integers, FiniteSets, FiniteSetsExt, TLC
VARIABLE x
Init == x = 0
Next == x' = kSubset("a", <<>>)
====
INIT Init
NEXT Next
