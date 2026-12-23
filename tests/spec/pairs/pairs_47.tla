\* error=divide_by_zero, expr=tlcget, carrier=operator_argument, place=guard, property=deadlock, fairness=strong, symmetry=on, constraint=on, action_constraint=on, replacement=scoped_constant, instance=unnamed, alias=on
---- MODULE pairs_47 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
Pass(a) == a + 0
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ (Pass(IF TLCGet("level") >= 0 THEN (IF x = 1 THEN x \div 0 ELSE x % 2) ELSE 0)) = x % 2 /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
