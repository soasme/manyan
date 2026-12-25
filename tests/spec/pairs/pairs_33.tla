\* error=failing_argument, expr=choose, carrier=fold, place=action_constraint, property=invariant_violated, fairness=weak, view=on, symmetry=on, constraint=on, action_constraint=on, replacement=calls_original, instance=substitution, alias=on, postcondition=on
---- MODULE pairs_33 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
CONSTANT S
VARIABLES x, y, z
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Inv == x < 1 /\ TRUE
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ (FoldSet(LAMBDA p1, p2 : (CHOOSE k \in {0, 1} : k = (IF x = 1 THEN Len([e3 \in {0} |-> <<e3>>][x]) ELSE x % 2)) + p2, 0, {x})) = x % 2
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
INVARIANT Inv
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
