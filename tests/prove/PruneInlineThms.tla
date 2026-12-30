---- MODULE PruneInlineThms ----
\* Theorems only, as SequenceTheorems is: what it instantiates for their
\* proofs, it does not export.
EXTENDS Naturals
LOCAL INSTANCE InlineC
\* its proof uses InlineC's Two; its statement names none of InlineC's
THEOREM ThmsZero == 0 + 0 = 0
  BY DEF Two
====
