---- MODULE fpmem_bytes ----
\* -fpmem past 1 is bytes, which TLC warns of first.
\* options: -fpmem 1048576
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
