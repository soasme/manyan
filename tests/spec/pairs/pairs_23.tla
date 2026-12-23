\* error=no_case_arm, expr=tlc_functions, carrier=record, place=enabled, property=refinement_holds, fairness=weak, view=on, action_constraint=on, replacement=scoped_calls_original, instance=unnamed, alias=on
---- MODULE pairs_23 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
R == INSTANCE Abs WITH a <- x
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Val == ENABLED (x' = ([f |-> (0 :> 0 @@ 1 :> 1)[(IF x = 1 THEN CASE x = 0 -> 0 ELSE x % 2)]].f) /\ x' = x % 2)
Prop == R!ASpec
View == <<x % 2, y>>
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT Ok <- [Helper] Bad
INVARIANT Val
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
ALIAS Alias
