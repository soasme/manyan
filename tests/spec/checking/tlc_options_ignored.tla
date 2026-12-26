---- MODULE tlc_options_ignored ----
\* TLC's -fpbits, -cleanup and -gzip change nothing that is printed, and are
\* accepted for its command lines.
\* options: -fpbits 1 -cleanup -gzip -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x < 3
====
INIT Init
NEXT Next
INVARIANT Inv
