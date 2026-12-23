\* error=wrong_type, expr=tlc_functions, carrier=operator_argument, place=postcondition, property=refinement_violated, constraint=cuts, action_constraint=on, replacement=scoped_constant, instance=unnamed, postcondition=on
---- MODULE pairs_40 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
Pass(a) == a + 0
R == INSTANCE Abs WITH a <- x
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Prop == R!BadSpec
Con == x <= 0 /\ TRUE
ACon == x' <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ (Pass((0 :> 0 @@ 1 :> 1)[(IF 1 = 1 THEN Cardinality(1) ELSE 1 % 2)])) = 1 % 2
====
SPECIFICATION Spec
CONSTANT Lim <- [Helper] LimR
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
