---- MODULE fingerprint_except_dump ----
\* options: -dump states
\* TLC makes the record of an EXCEPT anew, without a source: the
\* fingerprint stack trace does not name the record of Init it came from.
VARIABLE x
Init == x \in {[a |-> 0]}
Next == x' = [x EXCEPT !.a = {x.a \cup {1}}]
====
INIT Init
NEXT Next
