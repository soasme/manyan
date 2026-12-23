\* error=tlcget_unset, expr=subset_quantifier, carrier=operator_argument, place=enabled, property=deadlock, action_constraint=cuts, replacement=scoped_constant, instance=substitution, postcondition=on
---- MODULE pairs_55 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
Pass(a) == a + 0
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step
Spec == Init /\ [][Next]_vars
Val == ENABLED (x' = (Pass(IF \E s \in SUBSET {0, 1} : (IF x = 1 THEN TLCGet(x + 98) ELSE x % 2) \in s THEN (IF x = 1 THEN TLCGet(x + 98) ELSE x % 2) ELSE 0)))
ACon == x' # 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Lim <- [HelperS] LimR
INVARIANT Val
ACTION_CONSTRAINT ACon
POSTCONDITION Post
