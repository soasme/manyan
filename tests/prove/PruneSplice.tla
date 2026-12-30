---- MODULE PruneSplice ----
\* open:
\* A module with an instance, extended first, and a module of theorems whose
\* LOCAL INSTANCE flattening leaves out: the instance dropped, the first
\* module is written in the place of its EXTENDS, as BlockingQueueFair_proofs is.
EXTENDS SpliceX, PruneSpliceThms, TLAPS
Start == v = 0
THEOREM Zeroed == Init => C!Zero /\ Start /\ K = 0
  BY KZero DEF Init, C!Zero, Start, ZeroOf
====
