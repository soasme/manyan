\* error=not_boolean, expr=lambda, carrier=instance_operator, place=fairness, property=leadsto_holds, fairness=weak, symmetry=on, constraint=on, action_constraint=cuts, replacement=calls_original, instance=named
---- MODULE pairs_19 ----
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
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ (B!Id((LET Apply(F(_), a) == F(a) IN Apply(LAMBDA k : k, (IF x = 1 THEN IF x THEN 0 ELSE 1 ELSE x % 2))))) >= 0)
Sym == Permutations(S)
Prop == (x = 1) ~> (x >= 0 /\ TRUE)
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
