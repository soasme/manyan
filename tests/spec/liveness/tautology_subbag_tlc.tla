---- MODULE tautology_subbag_tlc ----
\* TLC's bound on the level of SubBag's body, which binds an x, keeps Prop
\* from being one constant formula: no tautology. (soasme/manyan#310)
EXTENDS Naturals, FiniteSets, Bags
VARIABLE x
Spec == x = 0 /\ [][x' = x]_x
Prop == <>[](x = 0) => ~(Cardinality(SubBag(SetToBag({}))) > 1)
====
SPECIFICATION Spec
PROPERTY Prop
