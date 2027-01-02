---- MODULE view_sums_kinds ----
\* Under a VIEW, atoms of different kinds are different states: FALSE and 0,
\* 1 and a string, a string and a model value.
EXTENDS Naturals
CONSTANT m
VARIABLE x
Init ==
  \/ x = FALSE
  \/ x = 0
  \/ x = 1
  \/ x = 2
  \/ x = 3
  \/ x = "a"
  \/ x = "b"
  \/ x = "c"
  \/ x = "d"
  \/ x = m
  \/ x = TRUE
Next == x' = x
vars == x
====
CONSTANT m = m1
INIT Init
NEXT Next
VIEW vars
CHECK_DEADLOCK FALSE
