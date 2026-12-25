---- MODULE SpliceInline ----
\* A module with an instance, extended, whose other EXTENDS reach InlineC
\* twice: written in the place of its EXTENDS, as PaxosCommit_proof is.
EXTENDS SpliceX, InlineA, InlineB, TLAPS
Start == v = 0
THEOREM Both == Init => C!Zero /\ Start /\ Low + High = 7
  BY DEF Init, C!Zero, Start, ZeroOf, Low, High, Two, Double
====
