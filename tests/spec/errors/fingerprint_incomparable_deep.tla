---- MODULE fingerprint_incomparable_deep ----
\* A successor TLC can neither fingerprint nor compare, of a state past
\* the initial ones: TLC cannot find it again to print, and exits, a bug
\* of its own, printing the state, the \cup's operand that is no set bare.
VARIABLE x
Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE {x \cup {1}}
====
INIT Init
NEXT Next
