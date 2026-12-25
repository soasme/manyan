\* error=not_boolean, expr=tlc_functions, carrier=fold, place=next_and_fairness, property=leadsto_holds, fairness=strong, view=on, symmetry=on, constraint=on, action_constraint=cuts, replacement=scoped_constant, instance=unnamed, postcondition=on
---- MODULE pairs_50 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
CONSTANT S
VARIABLES x, y, z
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = (FoldSet(LAMBDA p1, p2 : ((0 :> 0 @@ 1 :> 1)[(IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2)]) + p2, 0, {x})) /\ (FoldSet(LAMBDA p1, p2 : ((0 :> 0 @@ 1 :> 1)[(IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2)]) + p2, 0, {x})) = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ (FoldSet(LAMBDA p1, p2 : ((0 :> 0 @@ 1 :> 1)[(IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2)]) + p2, 0, {x})) = x % 2)
Sym == Permutations(S)
Prop == (x = 1) ~> (x >= 0 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
