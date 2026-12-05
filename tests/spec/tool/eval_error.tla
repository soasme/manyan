---- MODULE eval_error ----
\* options: -tool
\* An error evaluating the next-state relation: TLC's exception holds the
\* message of the error, framed with its code within the message.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 \div (1 - x)
====
INIT Init
NEXT Next
