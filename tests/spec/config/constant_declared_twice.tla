---- MODULE constant_declared_twice ----
\* A constant two extended modules declare, which SANY warns of: the
\* configuration gives both declarations its value, as TLC.
EXTENDS TLC, CA, CB
ASSUME PrintT(<<A, B, c>>)
====
CONSTANT c = 5
