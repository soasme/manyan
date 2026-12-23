\* error=tlcget_unset, expr=sequence_operators, carrier=set_map, place=view, property=action_holds, fairness=strong, view=on, constraint=cuts, action_constraint=cuts, replacement=scoped_constant, instance=substitution
---- MODULE pairs_43 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Prop == [][x' # x /\ TRUE]_vars
View == <<x % 2, y, (CHOOSE a2 \in {Head(Tail(<<0>> \o Append(<<>>, (IF x = 1 THEN TLCGet(x + 98) ELSE x % 2)))) : a3 \in {0}} : TRUE)>>
Con == x <= 0 /\ TRUE
ACon == x' # 2 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Lim <- [HelperS] LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
