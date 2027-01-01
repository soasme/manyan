---- MODULE lower_except_minus ----
\* held[c] gains and loses elements in place: @ \cup {r} and @ \ {r} in an
\* EXCEPT are bits set and cleared in the words of held.
\* lowered: none given up
EXTENDS Naturals
VARIABLE held
Init == held = [c \in 1 .. 2 |-> {1, 2, 3}]
Add(c, r) == held' = [held EXCEPT ![c] = @ \cup {r}]
Del(c, r) == held' = [held EXCEPT ![c] = @ \ {r}]
Next == \E c \in 1 .. 2, r \in 1 .. 3 : Add(c, r) \/ Del(c, r)
TypeOK == \A c \in 1 .. 2 : held[c] \subseteq 1 .. 3
====

INIT Init
NEXT Next
INVARIANT TypeOK
