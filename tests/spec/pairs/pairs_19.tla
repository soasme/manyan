\* error=not_enumerable, expr=case, carrier=function, place=enabled, property=invariant_holds, fairness=weak, view=on, symmetry=on, action_constraint=on, replacement=calls_original, instance=substitution
---- MODULE pairs_19 ----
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
Inv == x >= 0 /\ TRUE
Val == ENABLED (x' = ([a1 \in {0, 1} |-> IF a1 = 0 THEN CASE (IF x = 1 THEN IF \A e2 \in Nat : e2 >= x THEN 0 ELSE 1 ELSE x % 2) = 0 -> 0 [] (IF x = 1 THEN IF \A e2 \in Nat : e2 >= x THEN 0 ELSE 1 ELSE x % 2) = 1 -> 1 ELSE 0][0]) /\ x' = x % 2)
View == <<x % 2, y>>
ACon == x' <= 2 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
INVARIANT Inv
INVARIANT Val
VIEW View
ACTION_CONSTRAINT ACon
