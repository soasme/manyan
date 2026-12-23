\* error=head_of_empty, expr=set_operators, carrier=function, place=next_and_property, property=always_eventually, fairness=weak, symmetry=on, constraint=on, replacement=calls_original, instance=substitution, alias=on
---- MODULE pairs_31 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = ([a1 \in {0, 1} |-> IF a1 = 0 THEN Cardinality(({(IF x = 1 THEN Head(SubSeq(<<0>>, 2, x)) ELSE x % 2)} \union {0}) \ {0}) ELSE 0][0]) /\ ([a1 \in {0, 1} |-> IF a1 = 0 THEN Cardinality(({(IF x = 1 THEN Head(SubSeq(<<0>>, 2, x)) ELSE x % 2)} \union {0}) \ {0}) ELSE 0][0]) = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == []<>(x >= 0 /\ ([a1 \in {0, 1} |-> IF a1 = 0 THEN Cardinality(({(IF x = 1 THEN Head(SubSeq(<<0>>, 2, x)) ELSE x % 2)} \union {0}) \ {0}) ELSE 0][0]) = x % 2)
Con == x <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
PROPERTY Prop
CONSTRAINT Con
ALIAS Alias
