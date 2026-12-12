---- MODULE Ledger ----
EXTENDS Naturals, FiniteSets
CONSTANT Record(_, _)
VARIABLE x, seen
Init == x = 0 /\ seen = {}
Next == x < 4 /\ x' = x + 1 /\ Record(x, seen)
Small == x + Cardinality(seen) < 6
====
