\* error=incomparable, expr=case, carrier=quantifier, place=action_constraint, property=stabilizes, fairness=strong, action_constraint=on, replacement=scoped_constant, instance=substitution, alias=on, postcondition=on
---- MODULE pairs_58 ----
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
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Prop == <>[](x = 0 /\ TRUE)
ACon == x' <= 2 /\ (IF \E a4 \in {0, 1} : a4 = CASE (IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2) = 0 -> 0 [] (IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2) = 1 -> 1 THEN CASE (IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2) = 0 -> 0 [] (IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2) = 1 -> 1 ELSE 0) = x % 2
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Lim <- [HelperS] LimR
PROPERTY Prop
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
