\* error=divide_by_zero, expr=sequence_operators, carrier=set_map, place=postcondition, property=invariant_holds, fairness=strong, symmetry=on, action_constraint=on, replacement=constant, instance=extends, alias=on, postcondition=on
---- MODULE pairs_45 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
CONSTANT S
VARIABLES x, y, z
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Sym == Permutations(S)
Inv == x >= 0 /\ TRUE
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ (CHOOSE a2 \in {Head(Tail(<<0>> \o Append(<<>>, (IF 1 = 1 THEN 1 \div 0 ELSE 1 % 2)))) : a3 \in {0}} : TRUE) >= 0
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
INVARIANT Inv
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
