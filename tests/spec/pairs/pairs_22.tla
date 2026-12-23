\* error=failing_argument, expr=recursive_function, carrier=tuple, place=assume, property=refinement_holds, fairness=strong, view=on, constraint=cuts, replacement=constant, instance=unnamed, postcondition=on
---- MODULE pairs_22 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n = 2
R == INSTANCE Abs WITH a <- x
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ SF_vars(Step /\ TRUE)
Prop == R!ASpec
View == <<x % 2, y>>
Con == x <= 0 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
ASSUME (<<(LET f[r \in 0..1] == IF r = 0 THEN 0 ELSE f[r - 1] + 1 IN f[(IF 1 = 1 THEN Len([e3 \in {0} |-> <<e3>>][1]) ELSE 1 % 2)]), 0>>[1]) >= 0
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
CONSTRAINT Con
POSTCONDITION Post
