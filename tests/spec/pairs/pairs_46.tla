\* error=not_enumerable, expr=record_except, carrier=instance_operator, place=constraint, property=always_eventually, fairness=strong, symmetry=on, constraint=on, replacement=calls_original, instance=named, alias=on
---- MODULE pairs_46 ----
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
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == []<>(x >= 0 /\ TRUE)
Con == x <= 2 /\ (B!Id([[a |-> 0, b |-> 1] EXCEPT !.a = (IF x = 1 THEN IF \A e2 \in Nat : e2 >= x THEN 0 ELSE 1 ELSE x % 2) + @].a)) = x % 2
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
PROPERTY Prop
CONSTRAINT Con
ALIAS Alias
