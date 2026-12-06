---- MODULE metadir_queue ----
\* options: -metadir meta
\* With -metadir the states expanded leave the store, as from TLC's
\* queue: a behavior found deep, and Trace, are rebuilt from fingerprints.
EXTENDS Naturals, Sequences, TLCExt
VARIABLES a, b, c, d, h
Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ h = 0
Up(v) == v < 17 /\ v' = v + 1
Next == /\ \/ Up(a) /\ UNCHANGED <<b, c, d>>
           \/ Up(b) /\ UNCHANGED <<a, c, d>>
           \/ Up(c) /\ UNCHANGED <<a, b, d>>
           \/ Up(d) /\ UNCHANGED <<a, b, c>>
        /\ h' = a' * 65536 + b' * 4096 + c' * 256 + d'
Deep == a + b + c + d = 60 /\ a = 17 /\ b = 17 => Len(Trace) < 60
====
INIT Init
NEXT Next
INVARIANT Deep
