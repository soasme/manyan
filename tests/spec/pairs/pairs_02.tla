\* error=head_of_empty, expr=recursive_function, carrier=fold, place=invariant, property=leadsto_violated, fairness=strong, view=on, symmetry=on, constraint=on, action_constraint=cuts, replacement=scoped_constant, instance=unnamed, alias=on, postcondition=on
---- MODULE pairs_02 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
CONSTANT S
VARIABLES x, y, z
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Val == (FoldSet(LAMBDA p1, p2 : ((LET f[r \in 0..1] == IF r = 0 THEN 0 ELSE f[r - 1] + 1 IN f[(IF x = 1 THEN Head(SubSeq(<<0>>, 2, x)) ELSE x % 2)])) + p2, 0, {x})) = x % 2
Prop == (x = 0 /\ TRUE) ~> (x = 7)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
INVARIANT Val
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
