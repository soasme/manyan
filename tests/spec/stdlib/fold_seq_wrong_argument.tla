---- MODULE fold_seq_wrong_argument ----
\* FoldLeft over a value that is no seq.
EXTENDS Integers, SequencesExt, TLC
Sum(a, b) == a + b
ASSUME PrintT(FoldLeft(Sum, 0, {1, 2}))
VARIABLE n
Init == n = 0
Next == UNCHANGED n
====
INIT Init
NEXT Next
