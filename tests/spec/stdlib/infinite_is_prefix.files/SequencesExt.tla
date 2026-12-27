---- MODULE SequencesExt ----
\* The operator the test uses: TLC and Manyan replace it by their own.
LOCAL INSTANCE Naturals
LOCAL INSTANCE Sequences
IsPrefix(s, t) == Len(s) <= Len(t) /\ SubSeq(s, 1, Len(s)) = SubSeq(t, 1, Len(s))
====
