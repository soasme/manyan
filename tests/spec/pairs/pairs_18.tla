\* error=missing_field, expr=fold, carrier=operator_argument, place=action_constraint, property=refinement_violated, fairness=weak, view=on, symmetry=on, action_constraint=cuts, replacement=scoped_constant, instance=substitution, alias=on, postcondition=on
---- MODULE pairs_18 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
CONSTANT S
VARIABLES x, y, z
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
Pass(a) == a + 0
R == INSTANCE Abs WITH a <- x
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == R!BadSpec
View == <<x % 2, y>>
ACon == x' # 2 /\ (Pass(FoldSet(LAMBDA e, acc : e + acc, 0, {(IF x = 1 THEN [a |-> x].b ELSE x % 2)}))) >= 0
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [HelperS] LimR
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
