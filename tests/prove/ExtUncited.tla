---- MODULE ExtUncited ----
\* open:
\* Nothing here cites ExtBase's theorem, so it is no goal of this module: its proof is
\* ExtBase's to check, and here would only be compiled (and its open steps counted) again.
EXTENDS ExtBase

THEOREM Zero == ASSUME NEW m \in Nat PROVE m + 0 = m
  OBVIOUS
====
