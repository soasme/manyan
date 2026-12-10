---- MODULE UndefInit ----
\* Init applies f outside its domain at x = 0: an undefined value, not a
\* Boolean TLA⁺ leaves open, and ref says at which state.
EXTENDS Naturals
VARIABLE x
f == [i \in 1..2 |-> TRUE]
Init == f[x]
Next == x' = x + 1
====
