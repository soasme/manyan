---- MODULE tautology_state_if ----
\* semantics: Prop is valid, so every behavior satisfies it.
\* TLC: tautology_state_if_tlc.
\* options: -strict
VARIABLE x
Spec == x = 0 /\ [][x' = x]_x
Prop == (IF FALSE THEN x = 0 ELSE FALSE) /\ <>FALSE => FALSE
====
SPECIFICATION Spec
PROPERTY Prop
