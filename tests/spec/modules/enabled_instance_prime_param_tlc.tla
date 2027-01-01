---- MODULE enabled_instance_prime_param_tlc ----
\* ENABLED through an instance: a parameter primed is its argument primed,
\* where the argument is a variable the instance substitutes; as TLC, it
\* keeps no value of that for the parameter's other reads.
EXTENDS Integers
VARIABLES x, y
I == INSTANCE Bound WITH v <- x + 0
Begin == x = 0 /\ y = 0
Move == x' = 0 /\ y' = y
Passed == ENABLED (x' = 1 - x /\ I!Step)
Read == ENABLED (x' = 1 /\ I!StepRead)
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
INVARIANT Passed
INVARIANT Read
