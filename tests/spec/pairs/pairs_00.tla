\* error=no_case_arm, expr=lambda, carrier=set_map, place=postcondition, property=invariant_violated, fairness=weak, symmetry=on, constraint=cuts, action_constraint=cuts, replacement=scoped_constant, instance=extends, alias=on, postcondition=on
---- MODULE pairs_00 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Inv == x < 1 /\ TRUE
Con == x <= 0 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ (CHOOSE a2 \in {(LET Apply(F(_), a) == F(a) IN Apply(LAMBDA k : k, (IF 1 = 1 THEN CASE 1 = 0 -> 0 ELSE 1 % 2))) : a3 \in {0}} : TRUE) = 1 % 2
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
INVARIANT Inv
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
