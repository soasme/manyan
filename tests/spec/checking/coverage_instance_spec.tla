---- MODULE coverage_instance_spec ----
\* options: -coverage 1
\* A SPECIFICATION reached through INSTANCE with parameters: TLC heads both
\* actions with the whole statement, naming neither
VARIABLE y
---- MODULE Inner ----
EXTENDS Naturals
VARIABLE v
Spec == (v = 0) /\ [][v' = (v + 1) % 3]_v
====
I(w) == INSTANCE Inner WITH v <- w
Whole == I(y)!Spec
====
SPECIFICATION Whole
