---- MODULE property_over_large_set ----
\* A property over 600 values has as many instances of its formula, each
\* kept compiled. Past 256 they were compiled again at every state, and the
\* memory of each lost: this took 1.6 GB, past the runner's limit.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 10000
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Seen == \A p \in 0..599 : []<>(x # p)
====
SPECIFICATION Spec
PROPERTY Seen
