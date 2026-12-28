---- MODULE alias_constant ----
\* An ALIAS that is a constant, the empty tuple, in a trace.
EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n < 3 /\ n' = n + 1
Small == n < 2
Blank == <<>>
====
INIT Init
NEXT Next
INVARIANT Small
ALIAS Blank
