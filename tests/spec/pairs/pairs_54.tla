\* error=incomparable, expr=set_operators, carrier=tuple, place=alias, property=false_conjunct, fairness=weak, view=on, symmetry=on, action_constraint=on, replacement=scoped_constant, instance=extends, alias=on, postcondition=on
---- MODULE pairs_54 ----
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
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == [](x < 7 /\ TRUE) /\ x = 7
View == <<x % 2, y>>
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y, v |-> (<<Cardinality(({(IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2)} \union {0}) \ {0}), 0>>[1])]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
