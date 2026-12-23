\* error=failing_argument, expr=recursive_function, carrier=quantifier, place=postcondition, property=action_holds, fairness=weak, symmetry=on, replacement=calls_original, alias=on, postcondition=on
---- MODULE pairs_59 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
CONSTANT S
VARIABLES x, y, z
Lim == 2
Ok(n) == n < Lim
LimR == 1
Bad(n) == n < 2 \/ n = 2
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == [][x' # x /\ TRUE]_vars
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ (IF \E a4 \in {0, 1} : a4 = (LET f[r \in 0..1] == IF r = 0 THEN 0 ELSE f[r - 1] + 1 IN f[(IF 1 = 1 THEN Len([e3 \in {0} |-> <<e3>>][1]) ELSE 1 % 2)]) THEN (LET f[r \in 0..1] == IF r = 0 THEN 0 ELSE f[r - 1] + 1 IN f[(IF 1 = 1 THEN Len([e3 \in {0} |-> <<e3>>][1]) ELSE 1 % 2)]) ELSE 0) >= 0
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Ok <- Bad
PROPERTY Prop
ALIAS Alias
POSTCONDITION Post
