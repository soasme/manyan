\* error=head_of_empty, expr=sequence_operators, carrier=set_map, place=invariant, property=false_conjunct, fairness=weak, symmetry=on, constraint=cuts, replacement=scoped_calls_original, instance=named
---- MODULE pairs_43 ----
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
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Val == (CHOOSE a2 \in {Head(Tail(<<0>> \o Append(<<>>, (IF x = 1 THEN Head(SubSeq(<<0>>, 2, x)) ELSE x % 2)))) : a3 \in {0}} : TRUE) = x % 2
Prop == [](x < 7 /\ TRUE) /\ x = 7
Con == x <= 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- [Helper] Bad
INVARIANT Val
PROPERTY Prop
CONSTRAINT Con
