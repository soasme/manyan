---- MODULE coverage_stored_sets ----
\* options: -coverage 1
\* The costs TLC charges as a state first holds a set it keeps lazy
EXTENDS Naturals, FiniteSets
VARIABLES a, b, c, d, e, f, g, n
Init == /\ a = <<SUBSET {1, 2, 3}, [f |-> [{1, 2} -> {3, 4, 5}]]>>
        /\ b = [p : {1, 2}, q : {3, 4, 5}]
        /\ c = {1, 2} \X {3} \X {4, 5}
        /\ d = {s \in SUBSET {1, 2} : s # {}}
        /\ e \in [{1} -> {2, 3}]
        /\ f = {h \in [{1, 2} -> {3, 4}] : h[1] = 3}
        /\ g = {}
        /\ n = 0
\* a set assigned to a successor costs once the state holds it: not where a
\* guard fails after it, once for two successors that share it
Next == /\ g' = SUBSET {n, 7}
        /\ n' \in {n + 1, n + 2}
        /\ n < 2
        /\ UNCHANGED <<a, b, c, d, e, f>>
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
