---- MODULE view_assert_continue ----
\* A standard module's EvalException out of the VIEW is reported as one, as TLC.
\* options: -deadlock -continue
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
View == IF x = 0 THEN x ELSE Assert(FALSE, "v")
====
INIT Init
NEXT Next
VIEW View
