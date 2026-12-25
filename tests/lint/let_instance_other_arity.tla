---- MODULE let_instance_other_arity ----
\* A LET instance under an instance of other arity: as SANY, each I!x clashes, then I.
---- MODULE Inner ----
A == TRUE
B == 2
====
I == INSTANCE Inner
P == LET I(p) == INSTANCE Inner IN 0
====
