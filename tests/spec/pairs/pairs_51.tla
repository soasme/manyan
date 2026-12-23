\* expr=choose, carrier=operator_argument, place=assume, property=eventually, fairness=weak, view=on, constraint=on, action_constraint=on, replacement=scoped_constant, instance=named, alias=on
---- MODULE pairs_51 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
Pass(a) == a + 0
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Prop == <>(x = 1 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
ASSUME (Pass(CHOOSE k \in {0, 1} : k = (1 % 2))) = 1 % 2
====
SPECIFICATION Spec
CONSTANT Lim <- [Helper] LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
