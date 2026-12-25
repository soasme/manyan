\* error=failing_argument, expr=set_operators, carrier=quantifier, place=postcondition, property=stabilizes, fairness=weak, constraint=cuts, action_constraint=cuts, replacement=calls_original, postcondition=on
---- MODULE pairs_44 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
Lim == 2
Ok(n) == n < Lim
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Prop == <>[](x = 0 /\ TRUE)
Con == x <= 0 /\ TRUE
ACon == x' # 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ (IF \E a4 \in {0, 1} : a4 = Cardinality(({(IF 1 = 1 THEN Len([e3 \in {0} |-> <<e3>>][1]) ELSE 1 % 2)} \union {0}) \ {0}) THEN Cardinality(({(IF 1 = 1 THEN Len([e3 \in {0} |-> <<e3>>][1]) ELSE 1 % 2)} \union {0}) \ {0}) ELSE 0) = 1 % 2
====
SPECIFICATION Spec
CONSTANT Ok <- Bad
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
