---- MODULE UndefName ----
\* Nope is defined nowhere, though no verdict reaches Unused: SANY rejects.
EXTENDS Naturals
Unused == Nope + 1
ASSUME 1 = 1
====
