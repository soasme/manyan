\* error=divide_by_zero, expr=case, carrier=instance_operator, place=guard, property=never, fairness=weak, view=on, action_constraint=on, replacement=constant, instance=substitution, alias=on
---- MODULE pairs_30 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ (B!Id(CASE (IF x = 1 THEN x \div 0 ELSE x % 2) = 0 -> 0 [] (IF x = 1 THEN x \div 0 ELSE x % 2) = 1 -> 1)) >= 0 /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Prop == <>(x = 7 /\ TRUE)
View == <<x % 2, y>>
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
ALIAS Alias
