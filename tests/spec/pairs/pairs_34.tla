\* error=missing_field, expr=subset_quantifier, carrier=record, place=assume, property=action_holds, fairness=weak, view=on, constraint=cuts, action_constraint=on, replacement=constant, instance=named, postcondition=on
---- MODULE pairs_34 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Prop == [][x' # x /\ TRUE]_vars
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
ACon == x' <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
ASSUME ([f |-> IF \E s \in SUBSET {0, 1} : (IF 1 = 1 THEN [a |-> 1].b ELSE 1 % 2) \in s THEN (IF 1 = 1 THEN [a |-> 1].b ELSE 1 % 2) ELSE 0].f) >= 0
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
