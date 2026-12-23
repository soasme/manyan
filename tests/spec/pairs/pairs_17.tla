\* error=no_case_arm, expr=set_operators, carrier=quantifier, place=constraint, property=deadlock, fairness=weak, constraint=on, action_constraint=cuts, replacement=scoped_calls_original, instance=unnamed, alias=on, postcondition=on
---- MODULE pairs_17 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Con == x <= 2 /\ (IF \E a4 \in {0, 1} : a4 = Cardinality(({(IF x = 1 THEN CASE x = 0 -> 0 ELSE x % 2)} \union {0}) \ {0}) THEN Cardinality(({(IF x = 1 THEN CASE x = 0 -> 0 ELSE x % 2)} \union {0}) \ {0}) ELSE 0) >= 0
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Ok <- [Helper] Bad
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
