\* error=missing_field, expr=tlc_functions, carrier=fold, place=constraint, property=deadlock, fairness=strong, constraint=on, replacement=scoped_calls_original, instance=unnamed, alias=on
---- MODULE pairs_47 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
VARIABLES x, y
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Con == x <= 2 /\ (FoldSet(LAMBDA p1, p2 : ((0 :> 0 @@ 1 :> 1)[(IF x = 1 THEN [a |-> x].b ELSE x % 2)]) + p2, 0, {x})) >= 0
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT Ok <- [Helper] Bad
CONSTRAINT Con
ALIAS Alias
