\* error=incomparable, expr=sequence_operators, carrier=quantifier, place=fairness, property=eventually, fairness=strong, symmetry=on, constraint=cuts, action_constraint=on, replacement=scoped_constant, instance=substitution, postcondition=on
---- MODULE pairs_26 ----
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
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ (IF \E a4 \in {0, 1} : a4 = Head(Tail(<<0>> \o Append(<<>>, (IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2)))) THEN Head(Tail(<<0>> \o Append(<<>>, (IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2)))) ELSE 0) = x % 2)
Sym == Permutations(S)
Prop == <>(x = 1 /\ TRUE)
Con == x <= 0 /\ TRUE
ACon == x' <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [HelperS] LimR
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
