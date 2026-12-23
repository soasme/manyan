\* error=not_enumerable, expr=record_except, carrier=record, place=property, property=leadsto_holds, fairness=weak, view=on, symmetry=on, constraint=cuts, replacement=calls_original, instance=extends, alias=on, postcondition=on
---- MODULE pairs_17 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == (x = 1) ~> (x >= 0 /\ ([f |-> [[a |-> 0, b |-> 1] EXCEPT !.a = (IF x = 1 THEN IF \A e2 \in Nat : e2 >= x THEN 0 ELSE 1 ELSE x % 2) + @].a].f) = x % 2)
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
PROPERTY Prop
VIEW View
CONSTRAINT Con
ALIAS Alias
POSTCONDITION Post
