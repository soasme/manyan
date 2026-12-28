---- MODULE literal_constraint_empty_call_stack ----
\* A literal CONSTRAINT is Java's ClassCastException, with no call stack in
\* TLC. (#861)
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE dial
Init == dial = 8
Next == dial' = dial
Keep == "yes"
====
INIT Init
NEXT Next
CONSTRAINT Keep
