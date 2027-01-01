---- MODULE enabled_prime_param_tlc ----
\* The twin of enabled_instance_prime_param_tlc, with no instance.
EXTENDS Integers
VARIABLES x, y
Next(a) == a' = a + 1
NextRead(a) == a' = 1 /\ a = 0
Begin == x = 0 /\ y = 0
Move == x' = 0 /\ y' = y
Passed == ENABLED (x' = 1 - x /\ Next(x + 0))
Read == ENABLED (x' = 1 /\ NextRead(x + 0))
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
INVARIANT Passed
INVARIANT Read
