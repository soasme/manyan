---- MODULE lower_seq_index ----
\* A sequence of records, read at an index and at its head, its length
\* compared, and written by Append and Tail in the variable's own words (a
\* variable that is a sequence, not the cell of a function): all as code, none
\* of it the checker's (specs/seq-layout). h is the head Tail must leave.
\* lowered: none given up
EXTENDS Naturals, Sequences
VARIABLES q, h
Init == q = <<[type |-> "a", clock |-> 1]>> /\ h = <<>>
Next == \/ Len(q) < 3 /\ \E t \in {"a", "b"}, c \in 1 .. 2 : q' = Append(q, [type |-> t, clock |-> c]) /\ h' = <<>>
        \/ Len(q) >= 2 /\ q[2].type = "a" /\ q' = Tail(q) /\ h' = <<q[2]>>
        \/ Len(q) = 1 /\ q' = Tail(q) /\ h' = <<>>
        \/ UNCHANGED <<q, h>>
TypeOK == q \in Seq([type : {"a", "b"}, clock : 1 .. 2]) /\ h \in Seq([type : {"a", "b"}, clock : 1 .. 2])
TailOK == h # <<>> => Head(q) = Head(h)
====

INIT Init
NEXT Next
INVARIANT TypeOK
INVARIANT TailOK
