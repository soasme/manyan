\* error=assert_false, expr=tlcset, carrier=function, place=assume, property=never, fairness=weak, view=on, symmetry=on, constraint=cuts, action_constraint=cuts, replacement=scoped_constant, instance=named, alias=on
---- MODULE pairs_04 ----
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
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Sym == Permutations(S)
Prop == <>(x = 7 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
ACon == x' # 2 /\ TRUE
Alias == [x |-> x, y |-> y]
ASSUME ([a1 \in {0, 1} |-> IF a1 = 0 THEN IF TLCSet(1, (IF 1 = 1 THEN IF Assert(1 = 0, "boom") THEN 0 ELSE 1 ELSE 1 % 2)) THEN TLCGet(1) ELSE 0 ELSE 0][0]) >= 0
====
SPECIFICATION Spec
CONSTANT S = {s1, s2}
SYMMETRY Sym
CONSTANT Lim <- [Helper] LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
ALIAS Alias
