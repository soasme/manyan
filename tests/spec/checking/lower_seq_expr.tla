---- MODULE lower_seq_expr ----
\* Append(q, e) and Tail(q) of a sequence in an expression, not the value of a
\* variable: their length is taken, they are compared, in a guard and an
\* invariant, each made as words of its own (specs/seq-layout).
\* lowered: none given up
EXTENDS Naturals, Sequences
VARIABLES q, n
Init == q = <<1>> /\ n = 0
Next == \/ Len(Append(q, 1)) <= 3 /\ q' = Append(q, 1) /\ n' = (n + 1) % 3
        \/ Len(Tail(q)) >= 1 /\ Tail(q) # q /\ q' = Tail(q) /\ n' = n
TypeOK == q \in Seq({1}) /\ n \in 0 .. 2 /\ Len(Append(q, 1)) <= 4 /\ Append(q, 1) # q /\ (q # <<>> => Len(Tail(q)) < Len(q))
====

INIT Init
NEXT Next
INVARIANT TypeOK
