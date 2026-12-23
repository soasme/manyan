\* error=head_of_empty, expr=fold, carrier=function, place=invariant, property=never, fairness=strong, view=on, symmetry=on, constraint=on, action_constraint=on, replacement=scoped_calls_original, instance=unnamed, alias=on
---- MODULE pairs_25 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
CONSTANT S
VARIABLES x, y, z
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Val == ([a1 \in {0, 1} |-> IF a1 = 0 THEN FoldSet(LAMBDA e, acc : e + acc, 0, {(IF x = 1 THEN Head(SubSeq(<<0>>, 2, x)) ELSE x % 2)}) ELSE 0][0]) >= 0
Prop == <>(x = 7 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- [Helper] Bad
INVARIANT Val
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
