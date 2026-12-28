---- MODULE at_most_on_string ----
\* <= applied to a string.
EXTENDS Integers
VARIABLE label
Start == label = "x"
Step == UNCHANGED label
Small == 0 <= label
====
INIT Start
NEXT Step
INVARIANT Small
