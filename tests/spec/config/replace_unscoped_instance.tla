\* D <- E without [M] leaves I!D as D, as TLC: the replacement calls the
\* definition it replaces (tlaplus/Examples' MCCheckpointCoordinationFailure).
---- MODULE replace_unscoped_instance ----
EXTENDS Base
Bad(n) ==
  LET B == INSTANCE Base IN
  \/ B!Ok(n)
  \/ n = 2
====
CONSTANT Ok <- Bad
INIT Init
NEXT Next
