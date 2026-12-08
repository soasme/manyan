---- MODULE fingerprint_function_int ----
\* (tlc-021) As fingerprint_function_int_deep in the second state: TLC's
\* search for it fails with a NullPointerException.
\* options: -deadlock
EXTENDS Integers
VARIABLES x, n
Init == x = <<1>> /\ n = 0
Next == /\ n < 2
        /\ n' = n + 1
        /\ x' = IF n = 0 THEN [i \in Int |-> i] ELSE <<2>>
====
INIT Init
NEXT Next
