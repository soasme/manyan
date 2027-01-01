---- MODULE lower_seq_outside ----
\* A sequence that holds an element outside S does not pack: TypeOK, which
\* the engine checks on its value, is violated, as TLC finds.
EXTENDS Naturals, Sequences
VARIABLE q
Init == q = <<>>
Next == Len(q) < 4 /\ q' = Append(q, Len(q))
TypeOK == q \in Seq({0, 1})
====

INIT Init
NEXT Next
INVARIANT TypeOK
