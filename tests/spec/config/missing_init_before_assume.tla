---- MODULE missing_init_before_assume ----
\* A module of variables with no initial predicate is refused before any
\* assumption is checked (#1056).
EXTENDS TLC
VARIABLE x
P == TRUE
ASSUME PrintT("assume")
====
PROPERTY P
