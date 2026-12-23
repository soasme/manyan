\* error=wrong_type, expr=lambda, carrier=record, place=postcondition, property=leadsto_holds, fairness=strong, view=on, symmetry=on, constraint=cuts, replacement=constant, instance=extends, alias=on, postcondition=on
---- MODULE pairs_05 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == (x = 1) ~> (x >= 0 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ ([f |-> (LET Apply(F(_), a) == F(a) IN Apply(LAMBDA k : k, (IF 1 = 1 THEN Cardinality(1) ELSE 1 % 2)))].f) >= 0
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ALIAS Alias
POSTCONDITION Post
