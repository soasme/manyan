\* error=no_witness, expr=tlcset, carrier=instance_operator, place=invariant, property=invariant_holds, fairness=strong, view=on, constraint=on, action_constraint=cuts, replacement=scoped_constant, instance=substitution, alias=on
---- MODULE pairs_15 ----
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
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Inv == x >= 0 /\ TRUE
Val == (B!Id(IF TLCSet(1, (IF x = 1 THEN CHOOSE e1 \in {0, 1} : e1 > x ELSE x % 2)) THEN TLCGet(1) ELSE 0)) = x % 2
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT Lim <- [HelperS] LimR
INVARIANT Inv
INVARIANT Val
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
