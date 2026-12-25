---- MODULE constant_definition_printed_before_missing_init ----
\* As TLC, a constant definition is evaluated before INIT is looked up.
EXTENDS TLC
VARIABLE x
C == Print(0, 1)
====
INIT Init
NEXT Next
