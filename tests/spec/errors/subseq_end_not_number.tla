---- MODULE subseq_end_not_number ----
\* SubSeq's end is no number: TLC's error names the argument.
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == SubSeq(<<x>>, 1, TRUE) = <<>>
====
INIT Init
NEXT Next
INVARIANT Inv
