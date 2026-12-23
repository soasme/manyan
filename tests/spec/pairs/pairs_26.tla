\* error=tlcget_unset, expr=strings, carrier=operator_argument, place=property, property=invariant_holds, view=on, symmetry=on, action_constraint=on, replacement=calls_original, instance=unnamed, alias=on, postcondition=on
---- MODULE pairs_26 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n = 2
Pass(a) == a + 0
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Sym == Permutations(S)
Inv == x >= 0 /\ (Pass(IF "a" \o "b" = "ab" /\ Len("ab") = 2 THEN (IF x = 1 THEN TLCGet(x + 98) ELSE x % 2) ELSE 0)) >= 0
View == <<x % 2, y>>
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
INVARIANT Inv
VIEW View
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
