\* error=no_witness, expr=record_except, carrier=set_map, place=postcondition, property=invariant_holds, view=on, constraint=on, action_constraint=cuts, replacement=scoped_calls_original, instance=unnamed, alias=on, postcondition=on
---- MODULE pairs_49 ----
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
Inv == x >= 0 /\ TRUE
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ (CHOOSE a2 \in {[[a |-> 0, b |-> 1] EXCEPT !.a = (IF 1 = 1 THEN CHOOSE e1 \in {0, 1} : e1 > 1 ELSE 1 % 2) + @].a : a3 \in {0}} : TRUE) = 1 % 2
====
SPECIFICATION Spec
CONSTANT Ok <- [Helper] Bad
INVARIANT Inv
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
