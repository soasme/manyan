---- MODULE Pruned ----
\* open:
\* PrunedA reached twice, and once more by the LOCAL INSTANCE of a module of
\* theorems, which flattening leaves out, as TLAPS-Bench's SumSequence has it.
EXTENDS PrunedThms, PrunedA, PrunedC, TLAPS
THEOREM Both == Double(2) + Triple(1) = 7
  BY DEF Double, Triple
====
