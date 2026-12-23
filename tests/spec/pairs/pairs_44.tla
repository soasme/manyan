\* error=head_of_empty, expr=let, carrier=tuple, place=postcondition, property=eventually, fairness=strong, replacement=calls_original, instance=substitution, postcondition=on
---- MODULE pairs_44 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Prop == <>(x = 1 /\ TRUE)
Post == TLCGet("stats").distinct > 0 /\ (<<LET v == (IF 1 = 1 THEN Head(SubSeq(<<0>>, 2, 1)) ELSE 1 % 2) w == v IN w, 0>>[1]) >= 0
====
SPECIFICATION Spec
CONSTANT Ok <- Bad
PROPERTY Prop
POSTCONDITION Post
