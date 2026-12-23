\* error=tlcget_unset, expr=tlcset, carrier=operator_argument, place=constraint, property=action_violated, fairness=strong, view=on, constraint=on, action_constraint=on, replacement=constant, instance=substitution, alias=on, postcondition=on
---- MODULE pairs_07 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE HelperS WITH h <- x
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
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Prop == [][x' > x /\ TRUE]_vars
View == <<x % 2, y>>
Con == x <= 2 /\ (Pass(IF TLCSet(1, (IF x = 1 THEN TLCGet(x + 98) ELSE x % 2)) THEN TLCGet(1) ELSE 0)) >= 0
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
