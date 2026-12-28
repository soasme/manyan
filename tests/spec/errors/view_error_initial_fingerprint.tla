---- MODULE view_error_initial_fingerprint ----
\* TLC lists the nested positions, not a fingerprint stack, where the VIEW fails on an initial state.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
View == <<x, {1} \subseteq 1>>
====
SPECIFICATION Spec
VIEW View
