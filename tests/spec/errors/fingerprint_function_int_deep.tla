---- MODULE fingerprint_function_int_deep ----
\* (tlc-021) A function over Int in the third state: TLC cannot fingerprint
\* it, nor find the state again to print it (TLC bug(5), exit 1).
\* options: -deadlock
EXTENDS Integers
VARIABLES x, n
Init == x = <<1>> /\ n = 0
Next == /\ n < 2
        /\ n' = n + 1
        /\ x' = IF n = 1 THEN [i \in Int |-> i] ELSE <<2>>
====
INIT Init
NEXT Next
