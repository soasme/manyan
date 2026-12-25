\* error=assert_false, expr=function_except, carrier=set_map, place=invariant, property=refinement_violated, fairness=weak, view=on, action_constraint=on, replacement=calls_original, instance=substitution, alias=on, postcondition=on
---- MODULE pairs_14 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
R == INSTANCE Abs WITH a <- x
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Val == (CHOOSE a2 \in {[[k \in 0..1 |-> k] EXCEPT ![0] = (IF x = 1 THEN IF Assert(x = 0, "boom") THEN 0 ELSE 1 ELSE x % 2), ![1] = @ + 1][0] : a3 \in {0}} : TRUE) = x % 2
Prop == R!BadSpec
View == <<x % 2, y>>
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Ok <- Bad
INVARIANT Val
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
