\* options: -workers 4
\* A state whose successor's invariant sets a register, which the search
\* runs: it expands the state again, so the worker that only found the
\* successor, another having claimed it, must not keep what it set (#1467).
---- MODULE register_redone_state ----
EXTENDS Naturals, Sequences, TLC
VARIABLES x, d
ASSUME TLCSet(1, 0) /\ TLCSet(2, 0)
Init == x \in 0..999 /\ d = 0
Next == d < 3 /\ TLCSet(1, TLCGet(1) + 1) /\ d' = d + 1
        /\ x' \in {(x - (x % 4)) + k : k \in 0..3}
Inv == d = 0 \/ TLCSet(2, 0)
RECURSIVE Sum(_, _)
Sum(s, i) == IF i > Len(s) THEN 0 ELSE s[i] + Sum(s, i + 1)
Post == Sum(TLCGet("all")[1], 1) = 3000
====
INIT Init
NEXT Next
INVARIANT Inv
POSTCONDITION Post
CHECK_DEADLOCK FALSE
