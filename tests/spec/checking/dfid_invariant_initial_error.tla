---- MODULE dfid_invariant_initial_error ----
\* -dfid: an invariant that fails to evaluate on an initial state.
\* semantics: TLC exits 0 for this error, and leaves out where it is.
\* options: -dfid 10 -workers 1
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x[1] = 0
====
INIT Init
NEXT Next
INVARIANT Inv
