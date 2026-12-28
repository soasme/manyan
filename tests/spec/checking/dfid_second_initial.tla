---- MODULE dfid_second_initial ----
\* -dfid: an error found expanding a second initial state is traced from
\* that state alone. TLC picks the initial state to start from at random,
\* and prints this where it picks pc = 0 first: else it prints what is left
\* of pc = 1's search too.
\* options: -dfid 10 -workers 1
EXTENDS Naturals
VARIABLE pc
Init == pc = 1 \/ pc = 0
Next == pc = 0 /\ pc' = 2
Inv == pc # 2
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
