---- MODULE SequencesExt ----
\* CommunityModules' operators of sequences TLC computes in Java; the
\* replacements of strings, and of other values by their definitions.
SetToSeqs(S) == {}
Contains(s, e) == FALSE
LongestCommonPrefix(S) == <<>>
FoldLeft(op(_, _), base, s) == base
FoldRight(op(_, _), s, base) == base
FoldLeftDomain(op(_, _), base, s) == base
FoldRightDomain(op(_, _), s, base) == base
ReplaceFirstSubSeq(r, s, t) == <<"definition">>
ReplaceAllSubSeqs(r, s, t) == <<"definition">>
RemoveFirst(s, e) == s
RemoveFirstMatch(s, Test(_)) == s
Suffixes(s) == {}
AllSubSeqs(s) == {}
IsPrefix(s, t) == FALSE
====
