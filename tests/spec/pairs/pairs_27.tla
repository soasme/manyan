\* error=not_enumerable, expr=bags, carrier=record, place=invariant, property=leadsto_violated, symmetry=on, action_constraint=cuts, replacement=calls_original, instance=named, alias=on
---- MODULE pairs_27 ----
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
Spec == Init /\ [][Next]_vars
Sym == Permutations(S)
Val == ([f |-> (LET v == (IF x = 1 THEN IF \A e2 \in Nat : e2 >= x THEN 0 ELSE 1 ELSE x % 2) IN CopiesIn(v, SetToBag({v})) * v)].f) >= 0
Prop == (x = 0 /\ TRUE) ~> (x = 7)
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
INVARIANT Val
PROPERTY Prop
ACTION_CONSTRAINT ACon
ALIAS Alias
