\* error=overflow, expr=tlc_functions, carrier=tuple, place=assume, property=leadsto_violated, fairness=weak, constraint=on, action_constraint=cuts, replacement=calls_original, instance=extends, postcondition=on
---- MODULE pairs_38 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
VARIABLES x, y
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Prop == (x = 0 /\ TRUE) ~> (x = 7)
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
ASSUME (<<(0 :> 0 @@ 1 :> 1)[(IF 1 = 1 THEN (2147483646 + 1) + 1 ELSE 1 % 2)], 0>>[1]) >= 0
====
SPECIFICATION Spec
CONSTANT Ok <- Bad
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
