\* error=not_boolean, expr=tlcget, carrier=tuple, place=enabled, property=refinement_violated, fairness=weak, view=on, symmetry=on, action_constraint=on, replacement=constant, instance=named, postcondition=on
---- MODULE pairs_27 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
R == INSTANCE Abs WITH a <- x
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Val == ENABLED (x' = (<<IF TLCGet("level") >= 0 THEN (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) ELSE 0, 0>>[1]) /\ x' = x % 2)
Prop == R!BadSpec
View == <<x % 2, y>>
ACon == x' <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
INVARIANT Val
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
POSTCONDITION Post
