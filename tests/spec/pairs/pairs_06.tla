\* error=no_witness, expr=lambda, carrier=quantifier, place=postcondition, property=leadsto_violated, fairness=weak, view=on, symmetry=on, constraint=on, action_constraint=on, replacement=constant, instance=substitution, postcondition=on
---- MODULE pairs_06 ----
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
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == (x = 0 /\ TRUE) ~> (x = 7)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ (IF \E a4 \in {0, 1} : a4 = (LET Apply(F(_), a) == F(a) IN Apply(LAMBDA k : k, (IF 1 = 1 THEN CHOOSE e1 \in {0, 1} : e1 > 1 ELSE 1 % 2))) THEN (LET Apply(F(_), a) == F(a) IN Apply(LAMBDA k : k, (IF 1 = 1 THEN CHOOSE e1 \in {0, 1} : e1 > 1 ELSE 1 % 2))) ELSE 0) = 1 % 2
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
