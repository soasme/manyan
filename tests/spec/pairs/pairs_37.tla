\* error=tlcget_unset, expr=set_operators, carrier=fold, place=postcondition, property=refinement_holds, view=on, symmetry=on, action_constraint=on, replacement=constant, instance=substitution, postcondition=on
---- MODULE pairs_37 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
CONSTANT S
VARIABLES x, y, z
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
R == INSTANCE Abs WITH a <- x
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Sym == Permutations(S)
Prop == R!ASpec
View == <<x % 2, y>>
ACon == x' <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ (FoldSet(LAMBDA p1, p2 : (Cardinality(({(IF 1 = 1 THEN TLCGet(1 + 98) ELSE 1 % 2)} \union {0}) \ {0})) + p2, 0, {1})) = 1 % 2
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
POSTCONDITION Post
