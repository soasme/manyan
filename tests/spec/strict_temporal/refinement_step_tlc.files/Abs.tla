---- MODULE Abs ----
EXTENDS Naturals, Sequences
VARIABLES x, q
Init == x = 0 /\ q = <<>>
Next == x' = x + 1 /\ q' = Append(q, x)
Spec == Init /\ [][Next]_<<x, q>>
====
