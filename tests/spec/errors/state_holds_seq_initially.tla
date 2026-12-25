---- MODULE state_holds_seq_initially ----
\* An initial state holds a set of all sequences: TLC names the value that
\* cannot be a variable's, then where it was evaluating.
EXTENDS Sequences
VARIABLE history
Init == history = Seq({"a"})
Next == UNCHANGED history
====
INIT Init
NEXT Next
