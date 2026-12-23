\* error=not_boolean, expr=set_operators, carrier=fold, place=assume, property=never, fairness=weak, symmetry=on, constraint=cuts, action_constraint=cuts, replacement=calls_original, instance=named, alias=on, postcondition=on
---- MODULE pairs_53 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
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
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == <>(x = 7 /\ TRUE)
Con == x <= 0 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
ASSUME (FoldSet(LAMBDA p1, p2 : (Cardinality(({(IF 1 = 1 THEN IF 1 THEN 0 ELSE 1 ELSE 1 % 2)} \union {0}) \ {0})) + p2, 0, {1})) >= 0
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
