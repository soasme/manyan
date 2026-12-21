---- MODULE RefineMapN ----
EXTENDS Naturals
VARIABLE c
Init == c = 0
Next == c' = c + 1
Spec == Init /\ [][Next]_c
====
