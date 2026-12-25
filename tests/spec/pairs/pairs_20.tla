\* error=no_witness, expr=bags, carrier=record, place=constraint, property=never, fairness=strong, symmetry=on, constraint=on, action_constraint=on, replacement=constant, instance=extends, postcondition=on
---- MODULE pairs_20 ----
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
Prop == <>(x = 7 /\ TRUE)
Con == x <= 2 /\ ([f |-> (LET v == (IF x = 1 THEN CHOOSE e1 \in {0, 1} : e1 > x ELSE x % 2) IN CopiesIn(v, SetToBag({v})) * v)].f) = x % 2
ACon == x' <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
