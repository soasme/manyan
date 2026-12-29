---- MODULE subseq_start_not_number ----
\* SubSeq's start is no number: TLC's error names the argument.
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == SubSeq(<<x>>, "a", 1) = <<>>
====
INIT Init
NEXT Next
INVARIANT Inv
