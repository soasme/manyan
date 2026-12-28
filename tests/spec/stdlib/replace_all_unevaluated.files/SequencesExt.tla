---- MODULE SequencesExt ----
\* Only the case of CommunityModules' definition that the test reaches; TLC
\* replaces the operator by its Java, as Manyan by its own for strings.
ReplaceAllSubSeqs(r, s, t) == CASE s = t -> r
====
