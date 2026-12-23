\* error=assert_false, expr=recursive_function, carrier=record, place=init, property=leadsto_holds, fairness=weak, symmetry=on, action_constraint=on, replacement=calls_original, alias=on, postcondition=on
---- MODULE pairs_37 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
Lim == 2
Ok(n) == n < Lim
LimR == 1
Bad(n) == n < 2 \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = ([f |-> (LET f[r \in 0..1] == IF r = 0 THEN 0 ELSE f[r - 1] + 1 IN f[(IF 1 = 1 THEN IF Assert(1 = 0, "boom") THEN 0 ELSE 1 ELSE 1 % 2)])].f) /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == (x = 1) ~> (x >= 0 /\ TRUE)
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
PROPERTY Prop
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
