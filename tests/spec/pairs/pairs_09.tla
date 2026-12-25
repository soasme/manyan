\* error=divide_by_zero, expr=fold, carrier=function, place=next_and_fairness, property=stabilizes, fairness=strong, view=on, symmetry=on, constraint=on, action_constraint=cuts, instance=substitution, alias=on, postcondition=on
---- MODULE pairs_09 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
CONSTANT S
VARIABLES x, y, z
B == INSTANCE HelperS WITH h <- x
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z \in S
Step == Ok(x) /\ x' = x + 1 /\ y' = ([a1 \in {0, 1} |-> IF a1 = 0 THEN FoldSet(LAMBDA e, acc : e + acc, 0, {(IF x = 1 THEN x \div 0 ELSE x % 2)}) ELSE 0][0]) /\ ([a1 \in {0, 1} |-> IF a1 = 0 THEN FoldSet(LAMBDA e, acc : e + acc, 0, {(IF x = 1 THEN x \div 0 ELSE x % 2)}) ELSE 0][0]) = x % 2 /\ z' \in S \ {z}
Reset == ~Ok(x) /\ x' = 0 /\ y' = y /\ UNCHANGED z
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ ([a1 \in {0, 1} |-> IF a1 = 0 THEN FoldSet(LAMBDA e, acc : e + acc, 0, {(IF x = 1 THEN x \div 0 ELSE x % 2)}) ELSE 0][0]) = x % 2)
Sym == Permutations(S)
Prop == <>[](x = 0 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
