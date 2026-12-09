---- MODULE OpenStep ----
\* The step from 0 is open (<<>>[1]), and the one from 5 to 99 is not
\* allowed whatever it is: not a behavior, but which step is first is open.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = IF x = 0 THEN <<>>[1] ELSE x + 1
====
