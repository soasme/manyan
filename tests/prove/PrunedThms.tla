---- MODULE PrunedThms ----
\* Theorems only, as SequenceTheorems is: what it instantiates for their
\* proofs, it does not export.
EXTENDS Naturals
LOCAL INSTANCE PrunedA
\* its proof uses PrunedA's Double; its statement names none of PrunedA's
THEOREM Zero == 0 + 0 = 0
  BY DEF Double
====
