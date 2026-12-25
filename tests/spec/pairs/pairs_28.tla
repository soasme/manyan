\* error=divide_by_zero, expr=strings, carrier=record, place=postcondition, property=deadlock, fairness=weak, symmetry=on, constraint=cuts, replacement=constant, instance=named, postcondition=on
---- MODULE pairs_28 ----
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
Next == Step
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Con == x <= 0 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ ([f |-> IF "a" \o "b" = "ab" /\ Len("ab") = 2 THEN (IF 1 = 1 THEN 1 \div 0 ELSE 1 % 2) ELSE 0].f) = 1 % 2
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
CONSTRAINT Con
POSTCONDITION Post
