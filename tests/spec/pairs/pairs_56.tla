\* error=divide_by_zero, expr=case, carrier=operator_argument, place=property, property=leadsto_holds, view=on, symmetry=on, replacement=scoped_constant, instance=extends, alias=on, postcondition=on
---- MODULE pairs_56 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
Pass(a) == a + 0
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Sym == Permutations(S)
Prop == (x = 1) ~> (x >= 0 /\ (Pass(CASE (IF x = 1 THEN x \div 0 ELSE x % 2) = 0 -> 0 [] (IF x = 1 THEN x \div 0 ELSE x % 2) = 1 -> 1)) >= 0)
View == <<x % 2, y>>
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
PROPERTY Prop
VIEW View
ALIAS Alias
POSTCONDITION Post
