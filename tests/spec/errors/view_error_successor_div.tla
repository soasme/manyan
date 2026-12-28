---- MODULE view_error_successor_div ----
\* A VIEW that divides by zero on a successor is TLC's EvalException, plainly.
EXTENDS Naturals
VARIABLE left
Init == left = 2
Next == left > 0 /\ left' = left - 1
Share == 12 \div left
====
INIT Init
NEXT Next
VIEW Share
