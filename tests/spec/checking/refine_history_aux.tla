---- MODULE refine_history_aux ----
\* A history variable h records them. It adds no behaviors, and is the mapping.
EXTENDS Naturals, Sequences
VARIABLES sum, n, h
vars == <<sum, n, h>>
Init == sum = 0 /\ n = 0 /\ h = <<>>
Next == n < 3 /\ n' = n + 1 /\ \E v \in 1..2 : sum' = sum + v /\ h' = Append(h, v)
Spec == Init /\ [][Next]_vars
High == INSTANCE SeenAll WITH total <- sum, seen <- h
Refines == High!Spec
====
SPECIFICATION Spec
PROPERTY Refines
CHECK_DEADLOCK FALSE
