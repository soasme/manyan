\* error=not_boolean, expr=recursive_operator, carrier=set_map, place=fairness, property=leadsto_violated, fairness=strong, view=on, symmetry=on, constraint=on, action_constraint=cuts, instance=unnamed, alias=on, postcondition=on
---- MODULE pairs_59 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
RECURSIVE Depth(_)
Depth(n) == IF n <= 0 THEN 0 ELSE 1 + Depth(n - 1)
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ (CHOOSE a2 \in {Depth((IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2)) : a3 \in {0}} : TRUE) = x % 2)
Sym == Permutations(S)
Prop == (x = 0 /\ TRUE) ~> (x = 7)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
