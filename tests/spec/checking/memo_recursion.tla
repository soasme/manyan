---- MODULE memo_recursion ----
\* A recursion does what its definitions do together: B prints through A,
\* though A is still being scanned where B calls it, so neither B's nor
\* C's calls are kept, as TLC computes each.
EXTENDS Integers, TLC
VARIABLE x
RECURSIVE A(_), B(_)
B(n) == IF n = 0 THEN TRUE ELSE A(n - 1)
A(n) == PrintT(<<"a", n>>) /\ \E d \in 0..n : B(d) /\ d = n
C(n) == x > 0 /\ B(n)
Init == x = 1
Next == x < 2 /\ x' = x + 1
Inv == B(2) /\ B(2) /\ C(1) /\ C(1)
====
INIT Init
NEXT Next
INVARIANT Inv
