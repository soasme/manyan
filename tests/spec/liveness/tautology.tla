---- MODULE tautology ----
\* semantics: Prop is valid, so every behavior satisfies it.
\* TLC: tautology_tlc.
\* options: -strict
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = 1 - x]_x
Prop == <>(x = 7) \/ (1 = 1)
====
SPECIFICATION Spec
PROPERTY Prop
