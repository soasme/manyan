\* error=head_of_empty, expr=sequence_operators, carrier=set_map, place=init, property=always_eventually, fairness=weak, view=on, symmetry=on, constraint=on, replacement=scoped_constant, instance=unnamed, alias=on, postcondition=on
---- MODULE pairs_13 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = (CHOOSE a2 \in {Head(Tail(<<0>> \o Append(<<>>, (IF 1 = 1 THEN Head(SubSeq(<<0>>, 2, 1)) ELSE 1 % 2)))) : a3 \in {0}} : TRUE) /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == []<>(x >= 0 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ALIAS Alias
POSTCONDITION Post
