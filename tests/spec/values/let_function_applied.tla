---- MODULE let_function_applied ----
\* A LET's f[x \in S] is one value, made by its first use: applied first it is
\* lazy, and so for every later use. (soasme/manyan#397)
EXTENDS Integers, TLC
VARIABLE phase
Sound == LET share[d \in 0..3] == 12 \div d
         IN share[4 - 1] = 4 /\ 0 \in DOMAIN share
Printed == LET f[d \in 0..3] == PrintT(d)
           IN f[3] /\ 0 \in DOMAIN f /\ f[2]
Whole == LET f[d \in 0..3] == PrintT(d)
         IN 0 \in DOMAIN f /\ 0 \in DOMAIN f /\ f[3]
Init == Sound /\ Printed /\ Whole /\ phase = "a"
Next == phase = "a" /\ phase' = "b"
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
