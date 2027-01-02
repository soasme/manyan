---- MODULE file_option ----
\* Option.tla on the spec's directory is read before the built-in Option.
EXTENDS Naturals, Option
VARIABLE x
Init == x = UNIT
Next == UNCHANGED x
Inv == x = 7 /\ Some(1) = 101
====
INIT Init
NEXT Next
INVARIANT Inv
