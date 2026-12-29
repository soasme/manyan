---- MODULE coverage_stored_sets ----
\* options: -coverage 1
\* The costs TLC charges as a state first holds a set it keeps lazy
EXTENDS Naturals, FiniteSets
VARIABLES a, b, c, d, e, n
Init == /\ a = <<SUBSET {1, 2, 3}, [f |-> [{1, 2} -> {3, 4, 5}]]>>
        /\ b = [p : {1, 2}, q : {3, 4, 5}]
        /\ c = {1, 2} \X {3} \X {4, 5}
        /\ d = {s \in SUBSET {1, 2} : s # {}}
        /\ e \in [{1} -> {2, 3}]
        /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<a, b, c, d, e>>
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
