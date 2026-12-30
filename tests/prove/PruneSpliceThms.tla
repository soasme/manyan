---- MODULE PruneSpliceThms ----
\* Theorems only, as SequenceTheorems is: what it instantiates for their
\* proofs, it does not export.
EXTENDS Naturals
LOCAL INSTANCE SpliceBase
\* its proof uses SpliceBase's ZeroOf; its statement names none of SpliceBase's
THEOREM ThmsZero == 0 + 0 = 0
  BY DEF ZeroOf
====
