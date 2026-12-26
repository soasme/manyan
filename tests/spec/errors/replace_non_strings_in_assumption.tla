---- MODULE replace_non_strings_in_assumption ----
\* As replace_non_strings_names_java_method, in an ASSUME. (#860)
EXTENDS Sequences, TLC, SequencesExt, Naturals
ASSUME PrintT(ReplaceAllSubSeqs(<<4>>, 3, <<4>>))
====
