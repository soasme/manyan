---- MODULE suppress_unification ----
\* -suppressMessages 4800: SANY's warning that two extended modules define
\* F alike is not printed, nor counted.
\* options: -suppressMessages 4800
EXTENDS as_error_a, as_error_b
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
