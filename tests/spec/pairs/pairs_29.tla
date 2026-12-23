\* error=failing_argument, expr=tlcget, carrier=instance_operator, place=init, property=deadlock, symmetry=on, constraint=cuts, action_constraint=on, replacement=calls_original, instance=substitution, alias=on
---- MODULE pairs_29 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = (B!Id(IF TLCGet("level") >= 0 THEN (IF 1 = 1 THEN Len([e3 \in {0} |-> <<e3>>][1]) ELSE 1 % 2) ELSE 0)) /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step
Spec == Init /\ [][Next]_vars
Sym == Permutations(S)
Con == x <= 0 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
