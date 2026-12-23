\* error=tlcget_unset, expr=choose, carrier=function, place=property, property=false_conjunct, constraint=cuts, replacement=scoped_calls_original, instance=substitution, postcondition=on
---- MODULE pairs_41 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Prop == [](x < 7 /\ ([a1 \in {0, 1} |-> IF a1 = 0 THEN CHOOSE k \in {0, 1} : k = (IF x = 1 THEN TLCGet(x + 98) ELSE x % 2) ELSE 0][0]) = x % 2) /\ x = 7
Con == x <= 0 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Ok <- [HelperS] Bad
PROPERTY Prop
CONSTRAINT Con
POSTCONDITION Post
