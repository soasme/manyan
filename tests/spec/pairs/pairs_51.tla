\* error=no_witness, expr=bags, carrier=set_map, place=constraint, property=action_violated, view=on, symmetry=on, constraint=on, replacement=calls_original, instance=unnamed, postcondition=on
---- MODULE pairs_51 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Sym == Permutations(S)
Prop == [][x' > x /\ TRUE]_vars
View == <<x % 2, y>>
Con == x <= 2 /\ (CHOOSE a2 \in {(LET v == (IF x = 1 THEN CHOOSE e1 \in {0, 1} : e1 > x ELSE x % 2) IN CopiesIn(v, SetToBag({v})) * v) : a3 \in {0}} : TRUE) >= 0
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
PROPERTY Prop
VIEW View
CONSTRAINT Con
POSTCONDITION Post
