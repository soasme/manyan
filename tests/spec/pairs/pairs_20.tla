\* error=domain, expr=strings, carrier=fold, place=enabled, property=action_holds, fairness=weak, constraint=on, action_constraint=on, replacement=constant, instance=substitution
---- MODULE pairs_20 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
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
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Val == ENABLED (x' = (FoldSet(LAMBDA p1, p2 : (IF "a" \o "b" = "ab" /\ Len("ab") = 2 THEN (IF x = 1 THEN <<0>>[x + 1] ELSE x % 2) ELSE 0) + p2, 0, {x})))
Prop == [][x' # x /\ TRUE]_vars
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
INVARIANT Val
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
