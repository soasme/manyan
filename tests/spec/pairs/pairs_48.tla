\* error=head_of_empty, expr=strings, carrier=instance_operator, place=assume, property=invariant_violated, constraint=cuts, replacement=scoped_constant, instance=named, alias=on
---- MODULE pairs_48 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Inv == x < 1 /\ TRUE
Con == x <= 0 /\ TRUE
Alias == [x |-> x, y |-> y]
ASSUME (B!Id(IF "a" \o "b" = "ab" /\ Len("ab") = 2 THEN (IF 1 = 1 THEN Head(SubSeq(<<0>>, 2, 1)) ELSE 1 % 2) ELSE 0)) >= 0
====
SPECIFICATION Spec
CONSTANT Lim <- [Helper] LimR
INVARIANT Inv
CONSTRAINT Con
ALIAS Alias
