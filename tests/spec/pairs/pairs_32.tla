\* error=incomparable, expr=subset_quantifier, carrier=instance_operator, place=property, property=action_holds, fairness=strong, symmetry=on, constraint=cuts, replacement=calls_original, instance=named, alias=on, postcondition=on
---- MODULE pairs_32 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == [][x' # x /\ (B!Id(IF \E s \in SUBSET {0, 1} : (IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2) \in s THEN (IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2) ELSE 0)) = x % 2]_vars
Con == x <= 0 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
PROPERTY Prop
CONSTRAINT Con
ALIAS Alias
POSTCONDITION Post
