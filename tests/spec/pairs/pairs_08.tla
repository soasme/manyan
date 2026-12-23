\* error=not_boolean, expr=subset_quantifier, carrier=quantifier, place=next_and_property, property=eventually, fairness=strong, symmetry=on, constraint=on, action_constraint=cuts, replacement=scoped_calls_original, instance=unnamed, alias=on
---- MODULE pairs_08 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = (IF \E a4 \in {0, 1} : a4 = IF \E s \in SUBSET {0, 1} : (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) \in s THEN (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) ELSE 0 THEN IF \E s \in SUBSET {0, 1} : (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) \in s THEN (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) ELSE 0 ELSE 0) /\ (IF \E a4 \in {0, 1} : a4 = IF \E s \in SUBSET {0, 1} : (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) \in s THEN (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) ELSE 0 THEN IF \E s \in SUBSET {0, 1} : (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) \in s THEN (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) ELSE 0 ELSE 0) = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == <>(x = 1 /\ (IF \E a4 \in {0, 1} : a4 = IF \E s \in SUBSET {0, 1} : (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) \in s THEN (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) ELSE 0 THEN IF \E s \in SUBSET {0, 1} : (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) \in s THEN (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2) ELSE 0 ELSE 0) = x % 2)
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- [Helper] Bad
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
