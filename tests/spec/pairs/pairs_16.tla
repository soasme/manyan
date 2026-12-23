\* error=not_enumerable, expr=set_operators, carrier=set_map, place=init, property=leadsto_violated, fairness=strong, view=on, symmetry=on, constraint=cuts, action_constraint=on, replacement=constant, postcondition=on
---- MODULE pairs_16 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
Lim == 2
Ok(n) == n < Lim
LimR == 1
Bad(n) == n < 2 \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = (CHOOSE a2 \in {Cardinality(({(IF 1 = 1 THEN IF \A e2 \in Nat : e2 >= 1 THEN 0 ELSE 1 ELSE 1 % 2)} \union {0}) \ {0}) : a3 \in {0}} : TRUE) /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == (x = 0 /\ TRUE) ~> (x = 7)
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
ACon == x' <= 2 /\ TRUE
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
POSTCONDITION Post
