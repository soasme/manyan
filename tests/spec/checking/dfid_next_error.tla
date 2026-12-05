---- MODULE dfid_next_error ----
\* -dfid: an error computing a state's successors is TLC's exception, with
\* the trace to the state; TLC then generates its successors again, to
\* report where the error is.
\* options: -dfid 10 -workers 1
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = IF x = 2 THEN 1 \div 0 ELSE x + 1
====
INIT Init
NEXT Next
