---- MODULE level_error_infix ----
\* A level error naming the infix % is reported, not a crash (sany-001).
EXTENDS Integers
VARIABLE v
Init == v = ((<>TRUE) % 1)
====
