\* error=failing_argument, expr=case, carrier=tuple, place=invariant, property=always_eventually, fairness=strong, symmetry=on, constraint=on, action_constraint=cuts, replacement=scoped_constant, instance=substitution, alias=on, postcondition=on
---- MODULE pairs_03 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Val == (<<CASE (IF x = 1 THEN Len([e3 \in {0} |-> <<e3>>][x]) ELSE x % 2) = 0 -> 0 [] (IF x = 1 THEN Len([e3 \in {0} |-> <<e3>>][x]) ELSE x % 2) = 1 -> 1, 0>>[1]) >= 0
Prop == []<>(x >= 0 /\ TRUE)
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [HelperS] LimR
INVARIANT Val
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
