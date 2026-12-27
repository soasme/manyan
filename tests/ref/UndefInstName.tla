---- MODULE UndefInstName ----
\* K!Nope is no definition of UndefN: SANY rejects the module, and so does
\* manyan-sem, which proves nothing of it.
EXTENDS Naturals
K == INSTANCE UndefN
ASSUME K!Nope = 41
====
