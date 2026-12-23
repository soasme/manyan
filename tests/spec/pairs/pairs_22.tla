\* error=wrong_type, expr=tlcset, carrier=operator_argument, place=next_and_fairness, property=false_conjunct, fairness=weak, symmetry=on, constraint=cuts, replacement=calls_original, instance=extends, alias=on
---- MODULE pairs_22 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
Pass(a) == a + 0
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = (Pass(IF TLCSet(1, (IF x = 1 THEN Cardinality(x) ELSE x % 2)) THEN TLCGet(1) ELSE 0)) /\ (Pass(IF TLCSet(1, (IF x = 1 THEN Cardinality(x) ELSE x % 2)) THEN TLCGet(1) ELSE 0)) = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ (Pass(IF TLCSet(1, (IF x = 1 THEN Cardinality(x) ELSE x % 2)) THEN TLCGet(1) ELSE 0)) = x % 2)
Sym == Permutations(S)
Prop == [](x < 7 /\ TRUE) /\ x = 7
Con == x <= 0 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
PROPERTY Prop
CONSTRAINT Con
ALIAS Alias
