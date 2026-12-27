---- MODULE strict_forall_step ----
\* semantics: the conjunction is FALSE as a member is, so there is no step.
\* TLC meets the error of the last member first.
\* options: -strict
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (\A i \in 1..3 : IF i = 3 THEN 1 = "a" ELSE i # 2) /\ x' = 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
