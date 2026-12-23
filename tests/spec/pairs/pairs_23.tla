\* error=no_case_arm, expr=recursive_operator, carrier=instance_operator, place=postcondition, property=always_eventually, fairness=strong, view=on, constraint=cuts, action_constraint=on, replacement=scoped_constant, instance=substitution, alias=on, postcondition=on
---- MODULE pairs_23 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
RECURSIVE Depth(_)
Depth(n) == IF n <= 0 THEN 0 ELSE 1 + Depth(n - 1)
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Prop == []<>(x >= 0 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ (B!Id(Depth((IF 1 = 1 THEN CASE 1 = 0 -> 0 ELSE 1 % 2)))) >= 0
====
SPECIFICATION Spec
CONSTANT Lim <- [HelperS] LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
