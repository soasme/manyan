---- MODULE view_error_stack ----
\* An error in the VIEW of a successor, which fails again as TLC finds the
\* state by equality: its nested expressions, an empty call stack (#213).
VARIABLE x
Init == x = 0
Next == x' = 1
V == CASE x = 0 -> x
====
INIT Init
NEXT Next
VIEW V
