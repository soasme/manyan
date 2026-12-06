---- MODULE integer_too_big ----
\* A number past 2^31 - 1 in the configuration.
EXTENDS Integers
CONSTANT N
VARIABLE x
Init == x = N
Next == UNCHANGED x
====
INIT Init
NEXT Next
CONSTANT N = 2147483648
