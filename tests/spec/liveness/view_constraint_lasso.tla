---- MODULE view_constraint_lasso ----
\* options: -fp 0
\* Under a VIEW that hides no state, TLC searches the state graph for the
\* cycle, as with no VIEW, and roots it where that search does (#356).
EXTENDS Naturals
VARIABLE s
Init == s \in {3, 4, 5, 6}
Next == s' \in <<{1, 2}, {2, 5, 6}, {2, 4, 6}, {1, 4, 5, 6}, {2, 4}, {3, 4}>>[s]
A0 == s' \in <<{1}, {5}, {}, {1, 4, 6}, {2, 4}, {4}>>[s]
A1 == s' \in <<{1}, {2}, {4}, {4, 5}, {2}, {4}>>[s]
Spec == Init /\ [][Next]_s /\ WF_s(A0) /\ SF_s(A1)
P0 == []<>(s \in {3})
P1 == <>[](s \in {4})
V == s
C == s # 1
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
PROPERTY P0 P1
VIEW V
CONSTRAINT C
