---- MODULE let_lazy_function_init ----
\* #1697: a lazy function a LET's name makes in Init, printing as it is
\* applied: each read makes it anew, as TLC does.
EXTENDS Integers, TLC
VARIABLE x
Init == LET f == [i \in 1..2 |-> IF PrintT(i) THEN i ELSE 0] IN
        /\ f[1] = 1 /\ f[1] = 1 /\ f[2] = 2
        /\ x = f[1]
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
