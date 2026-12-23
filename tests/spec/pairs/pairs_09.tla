\* error=domain, expr=let, carrier=record, place=assume, property=deadlock, fairness=weak, view=on, symmetry=on, constraint=cuts, action_constraint=cuts, replacement=constant, instance=unnamed, alias=on, postcondition=on
---- MODULE pairs_09 ----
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
Next == Step
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
ASSUME ([f |-> LET v == (IF 1 = 1 THEN <<0>>[1 + 1] ELSE 1 % 2) w == v IN w].f) >= 0
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
