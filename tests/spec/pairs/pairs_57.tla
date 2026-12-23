\* error=tlcget_unset, expr=fold, carrier=set_map, place=assume, property=eventually, view=on, constraint=on, instance=extends, postcondition=on
---- MODULE pairs_57 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt, Helper
VARIABLES x, y
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n = 2
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Prop == <>(x = 1 /\ TRUE)
View == <<x % 2, y>>
Con == x <= 2 /\ TRUE
Post == TLCGet("stats").distinct > 0 /\ TRUE
ASSUME (CHOOSE a2 \in {FoldSet(LAMBDA e, acc : e + acc, 0, {(IF 1 = 1 THEN TLCGet(1 + 98) ELSE 1 % 2)}) : a3 \in {0}} : TRUE) >= 0
====
SPECIFICATION Spec
PROPERTY Prop
VIEW View
CONSTRAINT Con
POSTCONDITION Post
