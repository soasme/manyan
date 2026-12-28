---- MODULE queue ----
EXTENDS Naturals, Sequences
\* 4095 states: a queue of at most 11 bits; only Get is fair.
VARIABLE q
Init == q = <<>>
Put == Len(q) < 11 /\ \E b \in {0, 1} : q' = Append(q, b)
Get == q # <<>> /\ q' = Tail(q)
Spec == Init /\ [][Put \/ Get]_q /\ WF_q(Get)
Relieved == (Len(q) = 11) ~> (Len(q) < 11)
Drains == []<>(q = <<>>)
Busy == <>[](q # <<>>)
Gets == []<><<Get>>_q
====
SPECIFICATION Spec
PROPERTY Relieved
PROPERTY Drains
PROPERTY Busy
PROPERTY Gets
