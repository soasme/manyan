\* options: -workers 4
\* As register_redone_state, for the _POSSIBLE counts: a state the search
\* expands again must count its witnesses once (#1467).
---- MODULE possible_redone_state ----
EXTENDS Naturals, Sequences, TLC
VARIABLES x, d
ASSUME TLCSet(2, 0)
Init == x \in 0..999 /\ d = 0
Next == d < 3 /\ d' = d + 1
        /\ x' \in {(x - (x % 4)) + k : k \in 0..3}
Inv == d = 0 \/ TLCSet(2, 0)
Moved == d > 0
Never == d > 3
RECURSIVE Sum(_, _)
Sum(s, i) == IF i > Len(s) THEN 0 ELSE s[i] + Sum(s, i + 1)
====
INIT Init
NEXT Next
INVARIANT Inv
_POSSIBLE Moved Never
CHECK_DEADLOCK FALSE
