---- MODULE InstAssumeUndefEmpty ----
\* So of a module with nothing to export.
EXTENDS Naturals
K == INSTANCE InstAssumeUndefE
ASSUME K!Nope = 41
====
