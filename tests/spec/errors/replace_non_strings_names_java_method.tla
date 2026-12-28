---- MODULE replace_non_strings_names_java_method ----
\* The definition a standard operator's Java method leaves a call to is
\* evaluated inside it: an error names the method. (#860)
EXTENDS Sequences, TLC, SequencesExt, Naturals
VARIABLE v
Init == v = 0
Next == UNCHANGED v
Inv == PrintT(ReplaceAllSubSeqs(<<4>>, 3, <<4>>))
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
