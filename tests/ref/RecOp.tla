---- MODULE RecOp ----
\* A RECURSIVE operator: the sum of a set of numbers.
EXTENDS Naturals
VARIABLE s
RECURSIVE Sum(_)
Sum(S) == IF S = {} THEN 0 ELSE LET x == CHOOSE x \in S : \A y \in S : x <= y IN x + Sum(S \ {x})
Init == s = {}
Next == \E n \in 1..3 : n \notin s /\ s' = s \cup {n}
Spec == Init /\ [][Next]_s
Inv == Sum(s) <= 6 /\ (s = 1..3 => Sum(s) = 6)
====
