---- MODULE coverage_enabled_unchanged ----
\* Under ENABLED, too, TLC counts an UNCHANGED that a step goes through: the
\* first three conjuncts are TLC's test model coverage/G (#1836).
\* options: -coverage 1
VARIABLES u1, u2
vars == << u1 >>
Keep == UNCHANGED u2
Init == u1 = TRUE /\ u2 = TRUE
Next == /\ UNCHANGED vars
        /\ UNCHANGED <<u1>>
        /\ UNCHANGED u1
        /\ Keep
Either == /\ \/ UNCHANGED u1
             \/ u1' = u1
          /\ UNCHANGED u2
Prop == ENABLED Next
Box == ENABLED [u1' = u1 /\ u2' = u2]_u1
Alt == ENABLED Either
====
INIT Init
NEXT Next
INVARIANT Prop
INVARIANT Box
INVARIANT Alt
CHECK_DEADLOCK FALSE
