\* error=wrong_type, expr=sequence_operators, carrier=operator_argument, place=fairness, property=always_eventually, fairness=strong, constraint=on, action_constraint=on, replacement=calls_original, instance=named
---- MODULE pairs_35 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
Pass(a) == a + 0
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ (Pass(Head(Tail(<<0>> \o Append(<<>>, (IF x = 1 THEN Cardinality(x) ELSE x % 2)))))) >= 0)
Prop == []<>(x >= 0 /\ TRUE)
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Ok <- Bad
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
