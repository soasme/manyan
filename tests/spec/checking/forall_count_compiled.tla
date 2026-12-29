---- MODULE forall_count_compiled ----
\* \A over a body that assigns nothing continues once for each way its
\* \E bodies hold, which the states generated count, as -comp counts them;
\* one that fails for a later binding, reported.
EXTENDS Integers
VARIABLE x
S == {1, 2, 3}
Init == x = 0
Next == \/ x < 4 /\ (\A a \in {1, 2} : \E b \in S : b >= a /\ b # x) /\ x' = x + 1
        \/ x = 4 /\ (\A a \in {1, 2, 3} : \E b \in S : IF a = 3 THEN b ELSE b > x - 9) /\ x' = 5
TypeOK == x \in 0..5
====

INIT Init
NEXT Next
INVARIANT TypeOK
