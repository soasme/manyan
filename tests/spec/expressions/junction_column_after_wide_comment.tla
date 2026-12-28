---- MODULE junction_column_after_wide_comment ----
\* A junction list's column counts a character outside the basic plane as two,
\* as Java's strings do.
EXTENDS TLC
Wide == (*🦉🦉*) \/ TRUE
                 \/ FALSE
                    /\ FALSE
Narrow == (*ø*) \/ TRUE
                \/ FALSE
                   /\ FALSE
ASSUME PrintT(<<Wide, Narrow>>)
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
====
INIT Init
NEXT Next
