\* error=incomparable, expr=set_operators, carrier=instance_operator, place=enabled, property=false_conjunct, fairness=strong, view=on, symmetry=on, constraint=cuts, action_constraint=cuts, replacement=constant, instance=extends
---- MODULE pairs_04 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Val == ENABLED (x' = (B!Id(Cardinality(({(IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2)} \union {0}) \ {0}))) /\ x' = x % 2)
Prop == [](x < 7 /\ TRUE) /\ x = 7
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
ACon == x' # 2 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
INVARIANT Val
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
