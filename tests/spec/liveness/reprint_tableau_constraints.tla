---- MODULE reprint_tableau_constraints ----
\* The successors TLC generates again for each property's graph are tested
\* against the model's constraints again, which print again.
\* options: -fp 0
EXTENDS Naturals, TLC
VARIABLE l
Init == l = 1
Next == l' = l + 1
Spec == Init /\ [][Next]_l
P == [](l <= 3 => [](l > 0))
Q == [](l <= 2 => [](l > 0))
C == PrintT(<<"C", l>>) /\ l < 4
AC == PrintT(<<"AC", l, l'>>)
====
SPECIFICATION Spec
PROPERTY P Q
CONSTRAINT C
ACTION_CONSTRAINT AC
CHECK_DEADLOCK FALSE
