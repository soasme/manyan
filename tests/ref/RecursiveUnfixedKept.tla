---- MODULE RecursiveUnfixedKept ----
\* R only grows (/\ and \/ use it positively), so a fixed point exists
\* (the least one) and the answer is kept, here with a guard in its body.
EXTENDS Naturals
RECURSIVE R(_)
R(n) == {x \in Nat : x = n \/ (n < 5 /\ x \in R(n + 1))}
ASSUME 3 \in R(0)
ASSUME 7 \notin R(0)
====
