---- MODULE java_error ----
\* options: -tool
\* An error in an operator TLC implements in Java, in an assumption: each
\* message within another is framed.
EXTENDS Naturals, TLC
ASSUME TLCGet("nope") = 1
VARIABLE x
Init == x = 0
Next == x' = x
====
INIT Init
NEXT Next
