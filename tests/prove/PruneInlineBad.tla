---- MODULE PruneInlineBad ----
\* open: Sides
\* As PruneInline, a false claim: it stays open.
EXTENDS InlineA, InlineB, PruneInlineThms, TLAPS
K == 1
I == INSTANCE InlineI
THEOREM Sides == I!Sum = Low + High
  BY DEF I!Sum, I!Low, I!High, I!Two, I!Double, Low, High, Two, Double, K
====
