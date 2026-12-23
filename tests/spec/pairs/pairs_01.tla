\* error=not_boolean, expr=tlcset, carrier=set_map, place=action_constraint, property=stabilizes, fairness=strong, view=on, symmetry=on, constraint=on, action_constraint=on, replacement=constant, instance=unnamed, alias=on, postcondition=on
---- MODULE pairs_01 ----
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
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == <>[](x = 0 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ (CHOOSE a2 \in {IF TLCSet(1, (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2)) THEN TLCGet(1) ELSE 0 : a3 \in {0}} : TRUE) >= 0
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
