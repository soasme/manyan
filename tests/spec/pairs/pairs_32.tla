\* error=incomparable, expr=choose, carrier=operator_argument, place=init, property=action_violated, fairness=weak, view=on, symmetry=on, action_constraint=cuts, replacement=scoped_calls_original, instance=named, postcondition=on
---- MODULE pairs_32 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
Pass(a) == a + 0
vars == <<x, y, z>>
Init == x = 0 /\ y = (Pass(CHOOSE k \in {0, 1} : k = (IF 1 = 1 THEN IF 1 = "a" THEN 0 ELSE 1 ELSE 1 % 2))) /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == [][x' > x /\ TRUE]_vars
View == <<x % 2, y>>
ACon == x' # 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- [Helper] Bad
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
POSTCONDITION Post
