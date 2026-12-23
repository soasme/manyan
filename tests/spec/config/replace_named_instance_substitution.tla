\* D <- E leaves I!D of a named instance with substitutions as D, as TLC
\* (#224).
---- MODULE replace_named_instance_substitution ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = ((x % 2))
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
ACon == x' <= 2 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Ok <- Bad
ACTION_CONSTRAINT ACon
