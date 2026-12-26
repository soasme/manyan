---- MODULE except_path_evaluated ----
\* TLC evaluates an EXCEPT's whole path before looking up its first part. (#851)
EXTENDS Naturals, TLC
VARIABLE a
I == a = [i \in {4} |-> 0]
N == a' = [a EXCEPT ![8][7 \div a[4]] = 0]
====
INIT I
NEXT N
CHECK_DEADLOCK FALSE
