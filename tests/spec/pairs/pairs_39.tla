\* error=divide_by_zero, expr=record_except, carrier=quantifier, place=fairness, property=stabilizes, fairness=weak, view=on, symmetry=on, constraint=on, instance=named, alias=on, postcondition=on
---- MODULE pairs_39 ----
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
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ (IF \E a4 \in {0, 1} : a4 = [[a |-> 0, b |-> 1] EXCEPT !.a = (IF x = 1 THEN x \div 0 ELSE x % 2) + @].a THEN [[a |-> 0, b |-> 1] EXCEPT !.a = (IF x = 1 THEN x \div 0 ELSE x % 2) + @].a ELSE 0) >= 0)
Sym == Permutations(S)
Prop == <>[](x = 0 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
PROPERTY Prop
VIEW View
CONSTRAINT Con
ALIAS Alias
POSTCONDITION Post
