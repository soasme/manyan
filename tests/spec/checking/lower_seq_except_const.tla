---- MODULE lower_seq_except_const ----
\* A function of sequences whose cell an EXCEPT sets to a value the step names
\* by an operator without arguments (ObjWAL's snap), not Append(@, m) or
\* Tail(@): the cell is written whole.
\* lowered: none given up
EXTENDS Naturals, Sequences
VARIABLES ch
Snap == <<1, 2>>
Init == ch = [i \in 1 .. 2 |-> <<>>]
Next == \/ \E i \in 1 .. 2, m \in {1, 2} : Len(ch[i]) < 2 /\ ch' = [ch EXCEPT ![i] = Append(@, m)]
        \/ \E i \in 1 .. 2 : ch' = [ch EXCEPT ![i] = Snap]
TypeOK == ch \in [1 .. 2 -> Seq({1, 2})]
====

INIT Init
NEXT Next
INVARIANT TypeOK
