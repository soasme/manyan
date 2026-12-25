\* error=missing_field, expr=strings, carrier=fold, place=invariant, property=action_violated, fairness=strong, view=on, symmetry=on, constraint=on, action_constraint=cuts, replacement=constant, instance=extends, alias=on, postcondition=on
---- MODULE pairs_13 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Val == (FoldSet(LAMBDA p1, p2 : (IF "a" \o "b" = "ab" /\ Len("ab") = 2 THEN (IF x = 1 THEN [a |-> x].b ELSE x % 2) ELSE 0) + p2, 0, {x})) = x % 2
Prop == [][x' > x /\ TRUE]_vars
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
INVARIANT Val
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
