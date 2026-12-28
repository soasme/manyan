---- MODULE refine_prophecy_aux ----
\* A prophecy variable p says it beforehand. p is any value, so every behavior
\* of the low spec remains.
EXTENDS Naturals, Sequences
VARIABLES out, p
vars == <<out, p>>
Init == out = 0 /\ p \in {1, 2}
Next == out = 0 /\ out' = p /\ UNCHANGED p
Spec == Init /\ [][Next]_vars
High == INSTANCE PickFirst WITH chosen <- p
Refines == High!Spec
====
SPECIFICATION Spec
PROPERTY Refines
CHECK_DEADLOCK FALSE
