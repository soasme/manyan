---- MODULE view_stdlib_error ----
\* A standard module's EvalException out of the VIEW is reported as one, as TLC.
\* options: -deadlock 
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1 - x
View == IF x = 0 THEN x ELSE Head(<<>>)
====
INIT Init
NEXT Next
VIEW View
