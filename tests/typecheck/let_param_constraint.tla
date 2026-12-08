---- MODULE let_param_constraint ----
\* (apalache-typechecker-001) n + 1 in a LET definition makes the parameter
\* n an Int, so ViaLet({TRUE}) is a type error.
\* semantics: Apalache 0.63.0 generalizes n inside the LET and answers [OK].
EXTENDS Integers
ViaLet(n) == LET k == n + 1 IN k
ViaLetIf(n) == LET a == IF n < 0 THEN -n ELSE n IN a
VARIABLE
  \* @type: Int;
  x
Init == x = ViaLet({TRUE}) \/ x = ViaLetIf({TRUE})
Next == UNCHANGED x
====
