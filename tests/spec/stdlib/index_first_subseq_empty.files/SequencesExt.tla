---- MODULE SequencesExt ----
EXTENDS Sequences, Naturals
SubSeqs(s) ==
  { SubSeq(s, i+1, j) : i, j \in 0..Len(s) }
IndexFirstSubSeq(s, t) ==
  LET last == CHOOSE i \in 0..Len(t) :
                /\ s \in SubSeqs(SubSeq(t, 1, i))
                /\ \A j \in 0..i-1 : s \notin SubSeqs(SubSeq(t, 1, j))
  IN last - (Len(s) - 1)
====
