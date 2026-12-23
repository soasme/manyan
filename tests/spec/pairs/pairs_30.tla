\* error=assert_false, expr=recursive_operator, carrier=operator_argument, place=constraint, property=false_conjunct, fairness=weak, symmetry=on, constraint=on, action_constraint=cuts, replacement=scoped_calls_original, instance=substitution, alias=on, postcondition=on
---- MODULE pairs_30 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
RECURSIVE Depth(_)
Depth(n) == IF n <= 0 THEN 0 ELSE 1 + Depth(n - 1)
Pass(a) == a + 0
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == [](x < 7 /\ TRUE) /\ x = 7
Con == x <= 2 /\ (Pass(Depth((IF x = 1 THEN IF Assert(x = 0, "boom") THEN 0 ELSE 1 ELSE x % 2)))) = x % 2
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- [HelperS] Bad
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
