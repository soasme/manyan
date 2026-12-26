---- MODULE strict_forall_step_tlc ----
\* As TLC without -strict: strict_forall_step, the error.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (\A i \in 1..3 : IF i = 3 THEN 1 = "a" ELSE i # 2) /\ x' = 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
