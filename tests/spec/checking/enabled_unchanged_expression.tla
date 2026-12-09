---- MODULE enabled_unchanged_expression ----
\* (tlc-012) ENABLED UNCHANGED e, e no variable or tuple of them, is
\* ENABLED (e' = e): x' = x is a successor, so each holds.
\* semantics: TLC evaluates e' before x' is assigned and fails, with the
\* message of a WF_v(A) whose A does not prime v.
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = IF ENABLED UNCHANGED (x + 1) THEN (x + 1) % 3 ELSE x
Inv == /\ ENABLED UNCHANGED (x + 1)
       /\ ENABLED UNCHANGED <<x>>[1]
       /\ ENABLED UNCHANGED (IF TRUE THEN x ELSE x)
       /\ ENABLED (UNCHANGED (x + 1) /\ x' = x)
       /\ ENABLED (x' = x /\ UNCHANGED (x + 1))
       \* x % 2 is kept by x' = x + 2 too: the conjunct after decides
       /\ ENABLED (UNCHANGED (x % 2) /\ x' = x + 2)
       /\ ~ENABLED (UNCHANGED (x + 1) /\ x' = x + 2)
====
INIT Init
NEXT Next
INVARIANT Inv
