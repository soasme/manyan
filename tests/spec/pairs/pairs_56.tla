\* error=failing_argument, expr=bags, carrier=record, place=invariant, property=always_eventually, fairness=strong, view=on, symmetry=on, action_constraint=cuts, replacement=constant, instance=unnamed
---- MODULE pairs_56 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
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
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Val == ([f |-> (LET v == (IF x = 1 THEN Len([e3 \in {0} |-> <<e3>>][x]) ELSE x % 2) IN CopiesIn(v, SetToBag({v})) * v)].f) = x % 2
Prop == []<>(x >= 0 /\ TRUE)
View == <<x % 2, y>>
ACon == x' # 2 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
INVARIANT Val
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
