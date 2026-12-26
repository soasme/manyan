---- MODULE init_error_replay_continue_workers ----
\* options: -continue -workers 2
\* init_error_replay_continue with 2 workers, which crashed (#922). As TLC: an error in a property on an initial state, going on, is
\* reported, then Init replayed, each initial state generated checked
\* again, one seen too: s = 1 three times in all.
\* (make fuzz-live, round 1221.)
EXTENDS Naturals
VARIABLE s
Init == s = 1 \/ s \in {1, 2, 3}
Next == UNCHANGED s
Inv == s > 5
Bad(v) == IF v = 2 THEN <<>>[1] = 1 ELSE TRUE
P == <>Bad(s)
====
INIT Init
NEXT Next
INVARIANT Inv
PROPERTY P
