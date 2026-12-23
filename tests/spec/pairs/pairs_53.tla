\* error=wrong_type, expr=sequence_operators, carrier=instance_operator, place=enabled, property=never, fairness=strong, constraint=on, action_constraint=cuts, replacement=constant, instance=named
---- MODULE pairs_53 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE Helper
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
Val == ENABLED (x' = (B!Id(Head(Tail(<<0>> \o Append(<<>>, (IF x = 1 THEN Cardinality(x) ELSE x % 2)))))) /\ x' = x % 2)
Prop == <>(x = 7 /\ TRUE)
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
INVARIANT Val
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
