\* error=domain, expr=recursive_operator, carrier=quantifier, place=postcondition, property=action_holds, symmetry=on, constraint=on, action_constraint=cuts, replacement=scoped_constant, instance=substitution, postcondition=on
---- MODULE pairs_36 ----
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
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Sym == Permutations(S)
Prop == [][x' # x /\ TRUE]_vars
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ (IF \E a4 \in {0, 1} : a4 = Depth((IF 1 = 1 THEN <<0>>[1 + 1] ELSE 1 % 2)) THEN Depth((IF 1 = 1 THEN <<0>>[1 + 1] ELSE 1 % 2)) ELSE 0) = 1 % 2
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [HelperS] LimR
PROPERTY Prop
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
