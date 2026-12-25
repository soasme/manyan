\* error=assert_false, expr=bags, carrier=set_map, place=action_constraint, property=stabilizes, fairness=weak, symmetry=on, constraint=cuts, action_constraint=on, replacement=scoped_calls_original, instance=unnamed, alias=on, postcondition=on
---- MODULE pairs_11 ----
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
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == <>[](x = 0 /\ TRUE)
Con == x <= 0 /\ TRUE
ACon == x' <= 2 /\ (CHOOSE a2 \in {(LET v == (IF x = 1 THEN IF Assert(x = 0, "boom") THEN 0 ELSE 1 ELSE x % 2) IN CopiesIn(v, SetToBag({v})) * v) : a3 \in {0}} : TRUE) = x % 2
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- [Helper] Bad
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
