---- MODULE spec_constant_given_rows ----
\* A declared constant of no arguments given rows is its table, as to
\* TLC, so it is no specification: once a crash.
CONSTANT C
VARIABLE x
====
CONSTANT C(1) = 2
SPECIFICATION C
