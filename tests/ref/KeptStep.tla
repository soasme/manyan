---- MODULE KeptStep ----
\* [A]_v is A \/ v' = v, <<A>>_v is A /\ v' # v: on a step that keeps v,
\* that decides them, whatever Boolean A is ("s" = 2 TLA+ leaves open).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
P == [][x # 2 \/ x' = "s"]_x
Q == []<><<x = 2 /\ x' = "s">>_x
====
