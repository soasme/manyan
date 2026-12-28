---- MODULE huge_union_past_set_size ----
\* TLC stops building a union at -maxSetSize: no interval of it is made
\* first, however large (#838).
EXTENDS Integers, FiniteSets
VARIABLE lamp
Init == lamp = 4
Next == UNCHANGED lamp
Ok == Cardinality((-900000000..0) \cup {7}) > lamp
====
INIT Init
NEXT Next
INVARIANT Ok
