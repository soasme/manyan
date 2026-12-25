\* error=not_boolean, expr=sequence_operators, carrier=function, place=guard, property=deadlock, fairness=weak, symmetry=on, constraint=on, action_constraint=cuts, replacement=calls_original, instance=extends, alias=on
---- MODULE pairs_05 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ ([a1 \in {0, 1} |-> IF a1 = 0 THEN Head(Tail(<<0>> \o Append(<<>>, (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2)))) ELSE 0][0]) = x % 2 /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
