---- MODULE InstAssumeDef ----
\* The twin: K!Def is defined, and still proved.
EXTENDS Naturals, InstAssumeUndefL
K == INSTANCE InstAssumeUndefK
ASSUME K!Def = 41
====
