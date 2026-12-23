\* error=tlcget_unset, expr=fold, carrier=tuple, place=view, property=never, fairness=weak, view=on, symmetry=on, constraint=cuts, action_constraint=cuts, replacement=calls_original, instance=unnamed
---- MODULE pairs_18 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
CONSTANT S
VARIABLES x, y, z
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == <>(x = 7 /\ TRUE)
View == <<x % 2, y, IF (<<FoldSet(LAMBDA e, acc : e + acc, 0, {(IF x = 1 THEN TLCGet(x + 98) ELSE x % 2)}), 0>>[1]) = x % 2 THEN 0 ELSE x>>
Con == x <= 0 /\ TRUE
ACon == x' # 2 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
