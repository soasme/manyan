---- MODULE InstRec ----
\* InstRecN defines Fact, a recursive operator, and the instance keeps it:
\* proved as written.
EXTENDS Naturals
VARIABLE x
I == INSTANCE InstRecN
Init == x = 1
Next == x < 3 /\ I!Next
Inv == x \in {1, 2, 6}
Ok == I!Fact(3) = 6
====
