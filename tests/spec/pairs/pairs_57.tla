\* error=tlcget_unset, expr=strings, carrier=record, place=enabled, property=stabilizes, action_constraint=on, replacement=calls_original, instance=unnamed, alias=on, postcondition=on
---- MODULE pairs_57 ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Bags
VARIABLES x, y
INSTANCE Helper
LimR == 1
Bad(n) == n < 2 \/ n \in {2, 3}
vars == <<x, y>>
Init == x = 0 /\ y = 0
Step == Ok(x) /\ x' = x + 1 /\ y' = x % 2
Reset == ~Ok(x) /\ x' = 0 /\ y' = y
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars
Val == ENABLED (x' = ([f |-> IF "a" \o "b" = "ab" /\ Len("ab") = 2 THEN (IF x = 1 THEN TLCGet(x + 98) ELSE x % 2) ELSE 0].f) /\ x' = x % 2)
Prop == <>[](x = 0 /\ TRUE)
ACon == x' <= 2 /\ TRUE
Alias == [x |-> x, y |-> y]
Post == TLCGet("stats").distinct > 0 /\ TRUE
====
SPECIFICATION Spec
CONSTANT Ok <- Bad
INVARIANT Val
PROPERTY Prop
ACTION_CONSTRAINT ACon
ALIAS Alias
POSTCONDITION Post
