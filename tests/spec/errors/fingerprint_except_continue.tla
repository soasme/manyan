---- MODULE fingerprint_except_continue ----
\* options: -continue
\* TLC makes the tuple of an EXCEPT anew, without a source: comparing it
\* fails in the equals of the part it changed.
VARIABLE x
Init == x = <<0, 0>>
Next == x' = [x EXCEPT ![2] = {x[2] \cup {1}}]
====
INIT Init
NEXT Next
