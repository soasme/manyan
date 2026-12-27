---- MODULE strict_forall_step_assert ----
\* semantics: the conjunction is FALSE as a member is, so there is no step.
\* TLC meets the error of the last member first.
\* options: -strict
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == (\A i \in {"a", "b", "c"} : IF i = "c" THEN Assert(FALSE, "c") ELSE i # "b")
        /\ x' = 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
