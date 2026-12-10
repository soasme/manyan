---- MODULE alias_format_width_continue ----
\* options: -continue
\* As alias_format_width, with -continue: Java's OutOfMemoryError, printing
\* the behavior, is no Exception, so it leaves TLC's check of the invariant
\* for the step's report, which prints the initial state as it is.
\* (fuzz-check 1217.)
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0
Alias == [x |-> x, _format |-> "%2147483647s"]
====
INIT Init
NEXT Next
INVARIANT Inv
ALIAS Alias
