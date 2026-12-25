---- MODULE tautology_state_if_tlc ----
\* As TLC, an IF in a property whose guard evaluates without a state is its
\* branch at any level: the negation's conjunct FALSE makes it a tautology,
\* though the IF is a state predicate. (FuzzTLA mt, round T7.)
VARIABLE x
Spec == x = 0 /\ [][x' = x]_x
Prop == (IF FALSE THEN x = 0 ELSE FALSE) /\ <>FALSE => FALSE
====
SPECIFICATION Spec
PROPERTY Prop
