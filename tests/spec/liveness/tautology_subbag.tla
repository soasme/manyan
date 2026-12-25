---- MODULE tautology_subbag ----
\* semantics: Prop has no behavior that violates it.
\* TLC: tautology_subbag_tlc.
\* options: -strict
EXTENDS Naturals, FiniteSets, Bags
VARIABLE x
Spec == x = 0 /\ [][x' = x]_x
Prop == <>[](x = 0) => ~(Cardinality(SubBag(SetToBag({}))) > 1)
====
SPECIFICATION Spec
PROPERTY Prop
