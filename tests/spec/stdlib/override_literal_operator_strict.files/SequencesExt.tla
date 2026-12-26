---- MODULE SequencesExt ----
\* CommunityModules' operator the test uses: TLC replaces it by its Java,
\* as Manyan by its own.
FoldLeft(op(_, _), base, seq) == op(base, seq[1])
====
