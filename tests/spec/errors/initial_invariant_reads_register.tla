---- MODULE initial_invariant_reads_register ----
\* An invariant on an initial state reads a register as it is at that moment.
EXTENDS Naturals, TLC
VARIABLE seat
Init == seat \in 5..8 /\ TLCSet(2, seat * 11)
Next == UNCHANGED seat
Latest == PrintT(<<seat, TLCGet(2)>>) /\ TLCGet(2) = seat * 11
====
INIT Init
NEXT Next
INVARIANT Latest
