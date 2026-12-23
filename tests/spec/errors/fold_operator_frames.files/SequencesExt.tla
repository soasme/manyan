---- MODULE SequencesExt ----
\* CommunityModules' FoldLeft, which TLC computes in Java.
EXTENDS Sequences
FoldLeft(op(_, _), base, seq) == base
====
