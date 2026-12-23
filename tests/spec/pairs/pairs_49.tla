\* error=no_witness, expr=tlcset, carrier=instance_operator, place=guard, property=leadsto_violated, fairness=strong, symmetry=on, constraint=on, replacement=constant, instance=named, postcondition=on
---- MODULE pairs_49 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ (B!Id(IF TLCSet(1, (IF x = 1 THEN CHOOSE e1 \in {0, 1} : e1 > x ELSE x % 2)) THEN TLCGet(1) ELSE 0)) >= 0 /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == (x = 0 /\ TRUE) ~> (x = 7)
Con == x <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
PROPERTY Prop
CONSTRAINT Con
POSTCONDITION Post
