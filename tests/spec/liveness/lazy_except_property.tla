---- MODULE lazy_except_property ----
\* tlaplus#1515: an EXCEPT on a lazy function, applied in a temporal property.
EXTENDS Naturals
VARIABLE pc
F == [[i \in Nat |-> FALSE] EXCEPT ![2] = TRUE]
Init == pc = 0
Next == UNCHANGED pc
Spec == Init /\ [][Next]_pc
Prop == F[2] ~> FALSE
====
SPECIFICATION Spec
PROPERTY Prop
