---- MODULE fingerprint_incomparable_continue ----
\* options: -continue
\* With -continue TLC prints the behavior to a successor it can neither
\* fingerprint nor compare again, after the NullPointerException seeking
\* it threw, and fails comparing it: a FingerprintException's Java stack,
\* from the equals of the function's part, the function made anew.
VARIABLE x
Init == x = 0
Next == x' = [n \in {1, 2} |-> x \cup {1}]
====
INIT Init
NEXT Next
