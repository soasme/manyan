---- MODULE error_after_violation_order ----
\* Q is violated at the state where R fails to evaluate: as TLC, the first property is reported.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Q == TRUE => [](x # 0)
R == TRUE => [](CASE x < 1 -> TRUE)
B == (TRUE => [](x # 0)) /\ (TRUE => [](CASE x < 1 -> TRUE))
Q2 == TRUE => [](x # 2)
R2 == TRUE => [](CASE x < 3 -> TRUE)
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
PROPERTY Q R
