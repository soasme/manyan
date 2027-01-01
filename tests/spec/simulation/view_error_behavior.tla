---- MODULE view_error_behavior ----
\* TLC evaluates the VIEW of a simulated behavior's state as it prints it,
\* so an error in the view replaces the verdict: here the error of the
\* invariant, and the behavior with none of its states printed.
\* options: -simulate num=1 -seed 7
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == x < 1
View == IF \E n \in Nat : FALSE THEN 1 ELSE x
====
INIT Init
NEXT Next
VIEW View
INVARIANT Inv
CHECK_DEADLOCK FALSE
