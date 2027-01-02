---- MODULE lower_seq_ring ----
\* A channel into each of three nodes, a function of sequences of records: the
\* head of one is read by Head and at an index, its length compared, and Tail
\* and Append write the cells of the function, all as code, none of it the
\* checker's (specs/seq-layout).
\* lowered: none given up
EXTENDS Naturals, Sequences
VARIABLES ch, seen
Nodes == 1 .. 3
Succ(n) == (n % 3) + 1
Msg == [count : 0 .. 2, from : Nodes]
Init == ch = [n \in Nodes |-> IF n = 1 THEN <<[count |-> 0, from |-> 1]>> ELSE <<>>] /\ seen = [n \in Nodes |-> 0]
Pass == \E n \in Nodes :
          /\ Len(ch[n]) > 0 /\ Len(ch[Succ(n)]) < 2 /\ Head(ch[n]).count < 2
          /\ ch' = [ch EXCEPT ![n] = Tail(@), ![Succ(n)] = Append(@, [count |-> ch[n][1].count + 1, from |-> n])]
          /\ seen' = [seen EXCEPT ![n] = Head(ch[n]).count]
Spawn == \E n \in Nodes : Len(ch[n]) < 2 /\ ch' = [ch EXCEPT ![n] = Append(@, [count |-> 0, from |-> n])] /\ UNCHANGED seen
Drain == \E n \in Nodes : Len(ch[n]) > 0 /\ ch' = [ch EXCEPT ![n] = Tail(@)] /\ UNCHANGED seen
Next == Pass \/ Spawn \/ Drain
TypeOK == ch \in [Nodes -> Seq(Msg)] /\ seen \in [Nodes -> 0 .. 2]
====

INIT Init
NEXT Next
INVARIANT TypeOK
