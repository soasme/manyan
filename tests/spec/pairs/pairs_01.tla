\* error=failing_argument, expr=recursive_operator, carrier=operator_argument, place=next_and_property, property=leadsto_holds, fairness=strong, view=on, symmetry=on, constraint=on, action_constraint=on, replacement=constant, instance=substitution, alias=on
---- MODULE pairs_01 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
RECURSIVE Depth(_)
Depth(n) == IF n <= 0 THEN 0 ELSE 1 + Depth(n - 1)
Pass(a) == a + 0
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = (Pass(Depth((IF x = 1 THEN Len([e3 \in {0} |-> <<e3>>][x]) ELSE x % 2)))) /\ (Pass(Depth((IF x = 1 THEN Len([e3 \in {0} |-> <<e3>>][x]) ELSE x % 2)))) = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == (x = 1) ~> (x >= 0 /\ (Pass(Depth((IF x = 1 THEN Len([e3 \in {0} |-> <<e3>>][x]) ELSE x % 2)))) = x % 2)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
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
