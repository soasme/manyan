---- MODULE tuple_stored_dump ----
\* options: -dump states
\* With -dump too, a tuple taken from a stored state no longer knows the
\* expression that made it: TLC's states come back from its queue without.
EXTENDS Naturals
VARIABLE t, n
Init == t = <<1, 2>> /\ n = 1
Next == n' = n + 1 /\ t' = t /\ t[n + 1] > 0
====
INIT Init
NEXT Next
