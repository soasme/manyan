---- MODULE strict_forall_step_assert_tlc ----
\* As TLC without -strict: strict_forall_step_assert, the error.
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == (\A i \in {"a", "b", "c"} : IF i = "c" THEN Assert(FALSE, "c") ELSE i # "b")
        /\ x' = 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
