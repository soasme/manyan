\* options: -fp 0 -seed 0
\* A state's successors generated again, for a VIEW's temporal check, are
\* drawn as the search drew them; else fewer of them were read past (#1127).
---- MODULE view_random_element ----
EXTENDS Naturals, TLC
VARIABLES n, m
Init == n = 0 /\ m = 0
Next == \/ n' \in 1..RandomElement(0..3) /\ m' = m
        \/ m' \in 0..2 /\ n' = n
Spec == Init /\ [][Next]_<<n, m>>
Moves == <>(m > 0)
View == m
====
SPECIFICATION Spec
PROPERTY Moves
VIEW View
CHECK_DEADLOCK FALSE
