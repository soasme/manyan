---- MODULE view_error_behavior_later ----
\* As view_error_behavior, but the view fails on the second state: the first
\* is printed before it.
\* options: -simulate num=1 -seed 7
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == x < 1
View == IF x = 1 THEN 1 \div 0 ELSE x
====
INIT Init
NEXT Next
VIEW View
INVARIANT Inv
CHECK_DEADLOCK FALSE
