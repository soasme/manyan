\* error=not_enumerable, expr=subset_quantifier, carrier=fold, place=guard, property=false_conjunct, constraint=cuts, replacement=scoped_calls_original, instance=extends, alias=on, postcondition=on
---- MODULE pairs_42 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags, FiniteSetsExt, Helper
VARIABLES x, y
B == INSTANCE Helper
LimR == 1
Bad(n) == B!Ok(n) \/ n \in {2, 3}
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ (FoldSet(LAMBDA p1, p2 : (IF \E s \in SUBSET {0, 1} : (IF x = 1 THEN IF \A e2 \in Nat : e2 >= x THEN 0 ELSE 1 ELSE x % 2) \in s THEN (IF x = 1 THEN IF \A e2 \in Nat : e2 >= x THEN 0 ELSE 1 ELSE x % 2) ELSE 0) + p2, 0, {x})) = x % 2 /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Prop == [](x < 7 /\ TRUE) /\ x = 7
Con == x <= 0 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Ok <- [Helper] Bad
PROPERTY Prop
CONSTRAINT Con
ALIAS Alias
POSTCONDITION Post
