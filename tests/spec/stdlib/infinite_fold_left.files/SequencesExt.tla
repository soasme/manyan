---- MODULE SequencesExt ----
\* The operator the test uses: TLC and Manyan replace it by their own.
LOCAL INSTANCE Naturals
LOCAL INSTANCE Sequences
FoldLeft(op(_, _), base, seq) == base
====
