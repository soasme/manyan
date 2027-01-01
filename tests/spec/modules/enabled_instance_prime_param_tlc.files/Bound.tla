---- MODULE Bound ----
EXTENDS Integers
VARIABLE v
Next(a) == a' = a + 1
Step == Next(v)
NextRead(a) == a' = 1 /\ a = 0
StepRead == NextRead(v)
====
