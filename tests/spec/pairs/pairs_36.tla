\* error=not_boolean, expr=tlc_functions, carrier=function, place=alias, property=invariant_violated, fairness=strong, action_constraint=on, replacement=scoped_constant, instance=substitution, alias=on, postcondition=on
---- MODULE pairs_36 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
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
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Inv == x < 1 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y, v |-> ([a1 \in {0, 1} |-> IF a1 = 0 THEN (0 :> 0 @@ 1 :> 1)[(IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2)] ELSE 0][0])]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Lim <- [HelperS] LimR
INVARIANT Inv
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
