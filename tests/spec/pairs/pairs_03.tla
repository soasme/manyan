\* error=incomparable, expr=let, carrier=function, place=constraint, property=refinement_holds, fairness=weak, view=on, constraint=on, action_constraint=on, replacement=scoped_constant, instance=named, alias=on
---- MODULE pairs_03 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
R == INSTANCE Abs WITH a <- x
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Prop == R!ASpec
View == <<x % 2, y>>
Con == x <= 2 /\ ([a1 \in {0, 1} |-> IF a1 = 0 THEN LET v == (IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2) w == v IN w ELSE 0][0]) = x % 2
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT Lim <- [Helper] LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
