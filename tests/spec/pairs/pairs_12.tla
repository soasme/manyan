\* error=wrong_type, expr=choose, carrier=record, place=postcondition, property=false_conjunct, fairness=weak, view=on, constraint=on, action_constraint=on, replacement=scoped_constant, instance=substitution, alias=on, postcondition=on
---- MODULE pairs_12 ----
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
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Prop == [](x < 7 /\ TRUE) /\ x = 7
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ ([f |-> CHOOSE k \in {0, 1} : k = (IF 1 = 1 THEN Cardinality(1) ELSE 1 % 2)].f) = 1 % 2
====
SPECIFICATION Spec
CONSTANT Lim <- [HelperS] LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
