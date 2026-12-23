\* error=incomparable, expr=recursive_function, carrier=function, place=constraint, property=refinement_holds, view=on, constraint=on, replacement=scoped_constant, instance=extends
---- MODULE pairs_40 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, Helper
VARIABLES x, y
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
R == INSTANCE Abs WITH a <- x
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Prop == R!ASpec
View == <<x % 2, y>>
Con == x <= 2 /\ ([a1 \in {0, 1} |-> IF a1 = 0 THEN (LET f[r \in 0..1] == IF r = 0 THEN 0 ELSE f[r - 1] + 1 IN f[(IF x = 1 THEN IF x = "a" THEN 0 ELSE 1 ELSE x % 2)]) ELSE 0][0]) >= 0
====
SPECIFICATION Spec
CONSTANT Lim <- [Helper] LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
