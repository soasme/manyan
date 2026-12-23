\* error=domain, expr=fold, carrier=quantifier, place=init, property=invariant_violated, fairness=weak, view=on, action_constraint=on, replacement=scoped_constant, instance=extends, alias=on
---- MODULE pairs_42 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt, Helper
VARIABLES x, y
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = (IF \E a4 \in {0, 1} : a4 = FoldSet(LAMBDA e, acc : e + acc, 0, {(IF 1 = 1 THEN <<0>>[1 + 1] ELSE 1 % 2)}) THEN FoldSet(LAMBDA e, acc : e + acc, 0, {(IF 1 = 1 THEN <<0>>[1 + 1] ELSE 1 % 2)}) ELSE 0)
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Inv == x < 1 /\ TRUE
View == <<x % 2, y>>
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT Lim <- [Helper] LimR
INVARIANT Inv
VIEW View
ACTION_CONSTRAINT ACon
ALIAS Alias
