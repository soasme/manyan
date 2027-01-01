---- MODULE lower_seq ----
\* q's layout is a sequence's: a length, then cells (specs/seq-layout);
\* Append, Tail and Len computed of its value, packed back.
\* lowered: none given up
EXTENDS Naturals, Sequences
VARIABLES q, n
Init == q = <<>> /\ n = 0
Next == \/ /\ Len(q) < 3
           /\ \E m \in {1, 2} : q' = Append(q, m)
           /\ n' = (n + 1) % 4
        \/ /\ q # <<>>
           /\ q' = Tail(q)
           /\ n' = n
TypeOK == q \in Seq({1, 2}) /\ n \in 0 .. 3
====

INIT Init
NEXT Next
INVARIANT TypeOK
