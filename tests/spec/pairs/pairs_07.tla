\* error=overflow, expr=function_except, carrier=tuple, place=next_and_property, property=always_eventually, fairness=strong, view=on, symmetry=on, constraint=on, replacement=scoped_constant, instance=named, alias=on, postcondition=on
---- MODULE pairs_07 ----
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
Step == Ok(x) /\ x' = x + 1 /\ y' = (<<[[k \in 0..1 |-> k] EXCEPT ![0] = (IF x = 1 THEN (2147483646 + x) + x ELSE x % 2), ![1] = @ + 1][0], 0>>[1]) /\ (<<[[k \in 0..1 |-> k] EXCEPT ![0] = (IF x = 1 THEN (2147483646 + x) + x ELSE x % 2), ![1] = @ + 1][0], 0>>[1]) = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == []<>(x >= 0 /\ (<<[[k \in 0..1 |-> k] EXCEPT ![0] = (IF x = 1 THEN (2147483646 + x) + x ELSE x % 2), ![1] = @ + 1][0], 0>>[1]) = x % 2)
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
