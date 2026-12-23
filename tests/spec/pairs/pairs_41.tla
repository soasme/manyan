\* error=no_witness, expr=tlcget, carrier=fold, place=enabled, property=action_violated, fairness=strong, action_constraint=cuts, replacement=scoped_constant, instance=extends, postcondition=on
---- MODULE pairs_41 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt, Helper
VARIABLES x, y
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Val == ENABLED (x' = (FoldSet(LAMBDA p1, p2 : (IF TLCGet("level") >= 0 THEN (IF x = 1 THEN CHOOSE e1 \in {0, 1} : e1 > x ELSE x % 2) ELSE 0) + p2, 0, {x})))
Prop == [][x' > x /\ TRUE]_vars
ACon == x' # 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Lim <- [Helper] LimR
INVARIANT Val
PROPERTY Prop
ACTION_CONSTRAINT ACon
POSTCONDITION Post
