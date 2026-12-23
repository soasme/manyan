\* error=assert_false, expr=tlc_functions, carrier=compared_function, place=alias, property=invariant_violated, fairness=strong, view=on, constraint=cuts, action_constraint=cuts, replacement=constant, instance=substitution, alias=on, postcondition=on
---- MODULE pairs_16 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Inv == x < 1 /\ TRUE
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y, v |-> ((LET S == {{[c1 \in {0} |-> (0 :> 0 @@ 1 :> 1)[(IF x = 1 THEN IF Assert(x = 0, "boom") THEN 0 ELSE 1 ELSE x % 2)]]}} IN IF S = S THEN <<x % 2>> ELSE <<0>>)[1])]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
INVARIANT Inv
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
