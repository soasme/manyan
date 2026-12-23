\* error=no_witness, expr=subset_quantifier, carrier=tuple, place=init, property=refinement_violated, fairness=strong, symmetry=on, constraint=on, action_constraint=on, replacement=scoped_calls_original, instance=extends, alias=on, postcondition=on
---- MODULE pairs_06 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
R == INSTANCE Abs WITH a <- x
vars == <<x, y, z>>
Init == x = 0 /\ y = (<<IF \E s \in SUBSET {0, 1} : (IF 1 = 1 THEN CHOOSE e1 \in {0, 1} : e1 > 1 ELSE 1 % 2) \in s THEN (IF 1 = 1 THEN CHOOSE e1 \in {0, 1} : e1 > 1 ELSE 1 % 2) ELSE 0, 0>>[1]) /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == R!BadSpec
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- [Helper] Bad
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
