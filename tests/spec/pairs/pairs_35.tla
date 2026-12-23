\* error=overflow, expr=bags, carrier=operator_argument, place=enabled, property=eventually, symmetry=on, constraint=on, action_constraint=on, replacement=scoped_constant, instance=named, alias=on, postcondition=on
---- MODULE pairs_35 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
Pass(a) == a + 0
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Sym == Permutations(S)
Val == ENABLED (x' = (Pass((LET v == (IF x = 1 THEN (2147483646 + x) + x ELSE x % 2) IN CopiesIn(v, SetToBag({v})) * v))) /\ x' = x % 2)
Prop == <>(x = 1 /\ TRUE)
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
INVARIANT Val
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
