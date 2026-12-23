\* error=no_case_arm, expr=record_except, carrier=instance_operator, place=assume, property=action_holds, fairness=weak, view=on, symmetry=on, constraint=cuts, action_constraint=on, replacement=scoped_calls_original, instance=extends, postcondition=on
---- MODULE pairs_02 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == [][x' # x /\ TRUE]_vars
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
ACon == x' <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
ASSUME (B!Id([[a |-> 0, b |-> 1] EXCEPT !.a = (IF 1 = 1 THEN CASE 1 = 0 -> 0 ELSE 1 % 2) + @].a)) >= 0
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- [Helper] Bad
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
