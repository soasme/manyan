---- MODULE kept_definition_in_filter ----
\* A definition of state level used in a filter over SUBSET: its value, kept
\* once for the state, must not keep what testing each element makes (#1977).
\* By name and by an instance's substitution. Keeping it takes over 800 MB.
\* options: -memory 256M
\* oracle options: -workers 1
EXTENDS Naturals, FiniteSets
VARIABLE x
---- MODULE M ----
CONSTANT C
Filled == {R \in SUBSET (C \X C) : \A a, b \in C : R \cup {<<a, b, c>> : c \in C} # {}}
====
I == INSTANCE M WITH C <- {x, x + 1, x + 2, x + 3}
D == {x, x + 1, x + 2, x + 3}
Init == x = 0
Next == x' = 1 - x
Defined == Cardinality({R \in SUBSET (D \X D) : \A a, b \in D : R \cup {<<a, b, c>> : c \in D} # {}}) = 65536
Substituted == Cardinality(I!Filled) = 65536
====
INIT Init
NEXT Next
INVARIANTS Defined Substituted
