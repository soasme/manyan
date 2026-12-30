---- MODULE lower_seq_long ----
\* A sequence longer than its layout's cells does not pack: the engine
\* stores and expands it, and the search counts what TLC does.
EXTENDS Naturals, Sequences
VARIABLE q
Init == q = <<>>
Next == \/ Len(q) < 20 /\ q' = Append(q, IF Len(q) % 3 = 0 THEN "a" ELSE "b")
        \/ q # <<>> /\ q' = Tail(q)
TypeOK == q \in Seq({"a", "b"})
====

INIT Init
NEXT Next
INVARIANT TypeOK
