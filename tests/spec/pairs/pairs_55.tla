\* error=overflow, expr=tlcset, carrier=quantifier, place=property, property=leadsto_holds, fairness=weak, view=on, symmetry=on, action_constraint=on, replacement=constant, instance=substitution, postcondition=on
---- MODULE pairs_55 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == (x = 1) ~> (x >= 0 /\ (IF \E a4 \in {0, 1} : a4 = IF TLCSet(1, (IF x = 1 THEN (2147483646 + x) + x ELSE x % 2)) THEN TLCGet(1) ELSE 0 THEN IF TLCSet(1, (IF x = 1 THEN (2147483646 + x) + x ELSE x % 2)) THEN TLCGet(1) ELSE 0 ELSE 0) = x % 2)
View == <<x % 2, y>>
ACon == x' <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
POSTCONDITION Post
