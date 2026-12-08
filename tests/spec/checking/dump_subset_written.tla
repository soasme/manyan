---- MODULE dump_subset_written ----
\* -dump writes each state as it was made, its successors made from it, as
\* TLC keeps them: SUBSET S as written, in the successor too.
\* options: -difftrace -dump dot states
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = SUBSET (1..8) /\ y = [i \in 1..2 |-> SUBSET (1..7)]
Next == x' = x /\ y' = [y EXCEPT ![1] = SUBSET (1..2)]
Inv == y[1] = SUBSET (1..7)
====
INIT Init
NEXT Next
INVARIANT Inv
