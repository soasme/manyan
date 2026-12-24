---- MODULE tlcset_definition ----
\* TLC keeps no value of a definition of no parameters whose computing
\* reaches TLCSet: each use sets the registers again, as written.
EXTENDS Naturals, TLC
CONSTANT Probe(_)
Note == TLCSet(3, "first") /\ TLCSet(3, "last")
Mark(x) == Note
VARIABLE word
Start == word = "none" /\ TLCSet(3, "none")
Read == word = "none" /\ Probe(0) /\ word' = TLCGet(3)
Silent == word = "none"
====
INIT Start
NEXT Read
CHECK_DEADLOCK FALSE
INVARIANT Silent
CONSTANT Probe <- Mark
