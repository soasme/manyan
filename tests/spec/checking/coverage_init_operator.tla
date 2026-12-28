\* options: -coverage 60
\* -coverage of an initial conjunct that applies an operator to arguments:
\* as TLC, headed at the operator's body.
---- MODULE coverage_init_operator ----
EXTENDS Naturals
VARIABLE s
Start(v) == \E x \in 0..1: (v = x /\ v < 1)
Spec == Start(s) /\ [][UNCHANGED s]_s
====
SPECIFICATION Spec
