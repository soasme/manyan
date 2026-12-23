\* error=no_case_arm, expr=fold, carrier=set_map, place=property, property=action_violated, fairness=weak, view=on, symmetry=on, action_constraint=on, replacement=scoped_constant, instance=named, alias=on, postcondition=on
---- MODULE pairs_48 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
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
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == [][x' > x /\ (CHOOSE a2 \in {FoldSet(LAMBDA e, acc : e + acc, 0, {(IF x = 1 THEN CASE x = 0 -> 0 ELSE x % 2)}) : a3 \in {0}} : TRUE) = x % 2]_vars
View == <<x % 2, y>>
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
