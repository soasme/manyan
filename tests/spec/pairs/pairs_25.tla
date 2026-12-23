\* error=missing_field, expr=function_except, carrier=compared_function, place=postcondition, property=invariant_violated, view=on, constraint=cuts, action_constraint=cuts, replacement=scoped_calls_original, instance=unnamed, postcondition=on
---- MODULE pairs_25 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Inv == x < 1 /\ TRUE
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
ACon == x' # 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ ((LET S == {{[c1 \in {0} |-> [[k \in 0..1 |-> k] EXCEPT ![0] = (IF 1 = 1 THEN [a |-> 1].b ELSE 1 % 2), ![1] = @ + 1][0]]}} IN IF S = S THEN <<1 % 2>> ELSE <<0>>)[1]) = 1 % 2
====
SPECIFICATION Spec
CONSTANT Ok <- [Helper] Bad
INVARIANT Inv
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
