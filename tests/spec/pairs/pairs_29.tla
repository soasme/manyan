\* error=overflow, expr=case, carrier=compared_function, place=guard, property=refinement_violated, fairness=strong, view=on, constraint=on, action_constraint=cuts, replacement=calls_original, postcondition=on
---- MODULE pairs_29 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
Lim == 2
Ok(n) == n < Lim
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
R == INSTANCE Abs WITH a <- x
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ ((LET S == {{[c1 \in {0} |-> CASE (IF x = 1 THEN (2147483646 + x) + x ELSE x % 2) = 0 -> 0 [] (IF x = 1 THEN (2147483646 + x) + x ELSE x % 2) = 1 -> 1]}} IN IF S = S THEN <<x % 2>> ELSE <<0>>)[1]) = x % 2 /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Prop == R!BadSpec
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Ok <- Bad
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
