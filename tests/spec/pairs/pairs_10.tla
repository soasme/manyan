\* error=overflow, expr=fold, carrier=instance_operator, place=postcondition, property=never, fairness=weak, view=on, constraint=on, action_constraint=on, replacement=calls_original, instance=named, postcondition=on
---- MODULE pairs_10 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt
VARIABLES x, y
B == INSTANCE Helper
Lim == B!Lim
Ok(n) == B!Ok(n)
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Step /\ TRUE)
Prop == <>(x = 7 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
ACon == x' <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ (B!Id(FoldSet(LAMBDA e, acc : e + acc, 0, {(IF 1 = 1 THEN (2147483646 + 1) + 1 ELSE 1 % 2)}))) >= 0
====
SPECIFICATION Spec
CONSTANT Ok <- Bad
PROPERTY Prop
VIEW View
CONSTRAINT Con
ACTION_CONSTRAINT ACon
POSTCONDITION Post
