---- MODULE dfid_next_error_continue ----
\* -dfid -continue reports an error computing successors twice, the second
\* time as the iteration ends.
\* options: -dfid 10 -continue -workers 1
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == Assert(x < 2, "too far") /\ x' = x + 1
====
INIT Init
NEXT Next
