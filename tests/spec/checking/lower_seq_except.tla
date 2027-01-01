---- MODULE lower_seq_except ----
\* A function of sequences, as MCLamportMutex's network: Append(@, m) and
\* Tail(@) under EXCEPT, done in the successor's words (specs/seq-layout);
\* two clauses, one of each, and Head of a cell read.
\* lowered: none given up
EXTENDS Naturals, Sequences
VARIABLES ch
Init == ch = [i \in 1 .. 2 |-> <<>>]
Next == \/ \E i \in 1 .. 2, m \in {1, 2} : Len(ch[i]) < 2 /\ ch' = [ch EXCEPT ![i] = Append(@, m)]
        \/ \E i \in 1 .. 2 : ch[i] # <<>> /\ ch' = [ch EXCEPT ![i] = Tail(@)]
        \/ ch[1] # <<>> /\ Len(ch[2]) < 2 /\ ch' = [ch EXCEPT ![1] = Tail(@), ![2] = Append(@, Head(ch[1]))]
TypeOK == ch \in [1 .. 2 -> Seq({1, 2})]
====

INIT Init
NEXT Next
INVARIANT TypeOK
