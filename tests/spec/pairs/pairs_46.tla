\* error=tlcget_unset, expr=tlcget, carrier=instance_operator, place=assume, property=invariant_holds, fairness=weak, symmetry=on, constraint=on, action_constraint=cuts, replacement=scoped_calls_original, instance=substitution, postcondition=on
---- MODULE pairs_46 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Inv == x >= 0 /\ TRUE
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
ASSUME (B!Id(IF TLCGet("level") >= 0 THEN (IF 1 = 1 THEN TLCGet(1 + 98) ELSE 1 % 2) ELSE 0)) >= 0
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- [HelperS] Bad
INVARIANT Inv
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
