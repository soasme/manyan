\* error=not_enumerable, expr=tlcget, carrier=set_map, place=postcondition, property=refinement_holds, fairness=strong, view=on, constraint=cuts, action_constraint=cuts, replacement=constant, instance=named, alias=on, postcondition=on
---- MODULE pairs_10 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE Helper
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
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Prop == R!ASpec
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ (CHOOSE a2 \in {IF TLCGet("level") >= 0 THEN (IF 1 = 1 THEN IF \A e2 \in Nat : e2 >= 1 THEN 0 ELSE 1 ELSE 1 % 2) ELSE 0 : a3 \in {0}} : TRUE) = 1 % 2
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
