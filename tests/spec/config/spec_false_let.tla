---- MODULE spec_false_let ----
\* A conjunct of a specification that is a LET's constant definition is
\* followed into, as TLC does: here to No, which makes it trivial.
VARIABLE x
No == FALSE
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x /\ (LET f == No IN f)
====
SPECIFICATION Spec
