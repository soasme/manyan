\* error=tlcget_unset, expr=recursive_function, carrier=quantifier, place=fairness, property=always_eventually, fairness=weak, view=on, action_constraint=cuts, replacement=constant, instance=named, postcondition=on
---- MODULE pairs_21 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ (IF \E a4 \in {0, 1} : a4 = (LET f[r \in 0..1] == IF r = 0 THEN 0 ELSE f[r - 1] + 1 IN f[(IF x = 1 THEN TLCGet(x + 98) ELSE x % 2)]) THEN (LET f[r \in 0..1] == IF r = 0 THEN 0 ELSE f[r - 1] + 1 IN f[(IF x = 1 THEN TLCGet(x + 98) ELSE x % 2)]) ELSE 0) = x % 2)
Prop == []<>(x >= 0 /\ TRUE)
View == <<x % 2, y>>
ACon == x' # 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Lim <- LimR
PROPERTY Prop
VIEW View
ACTION_CONSTRAINT ACon
POSTCONDITION Post
