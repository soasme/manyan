---- MODULE InstAssumeUndef ----
\* K!Nope names nothing of InstAssumeUndefK, and SANY refuses it (Unknown
\* operator), though another module's LOCAL Nope is in scope.
EXTENDS Naturals, InstAssumeUndefL
K == INSTANCE InstAssumeUndefK
ASSUME K!Nope = 41
====
