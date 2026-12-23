\* error=overflow, expr=choose, carrier=operator_argument, place=enabled, property=eventually, fairness=strong, view=on, symmetry=on, action_constraint=cuts, replacement=scoped_constant, instance=named, alias=on
---- MODULE pairs_15 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
Pass(a) == a + 0
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Val == ENABLED (x' = (Pass(CHOOSE k \in {0, 1} : k = (IF x = 1 THEN (2147483646 + x) + x ELSE x % 2))))
Prop == <>(x = 1 /\ TRUE)
View == <<x % 2, y>>
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
INVARIANT Val
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
ALIAS Alias
