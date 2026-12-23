\* error=not_enumerable, expr=bags, carrier=operator_argument, place=fairness, property=invariant_violated, fairness=strong, symmetry=on, constraint=cuts, replacement=scoped_calls_original, instance=unnamed, alias=on, postcondition=on
---- MODULE pairs_24 ----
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
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ (Pass((LET v == (IF x = 1 THEN IF \A e2 \in Nat : e2 >= x THEN 0 ELSE 1 ELSE x % 2) IN CopiesIn(v, SetToBag({v})) * v))) >= 0)
Sym == Permutations(S)
Inv == x < 1 /\ TRUE
Con == x <= 0 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- [Helper] Bad
INVARIANT Inv
CONSTRAINT Con
ALIAS Alias
POSTCONDITION Post
