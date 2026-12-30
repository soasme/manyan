---- MODULE PruneInline ----
\* open:
\* An instanced module that reaches InlineC twice, and a module of theorems
\* whose LOCAL INSTANCE flattening leaves out: the instance dropped, the
\* EXTENDS are written in place, as EWD998_proof's are.
EXTENDS InlineA, InlineB, PruneInlineThms, TLAPS
K == 1
I == INSTANCE InlineI
THEOREM Sides == I!Sum = Low + High + K
  BY DEF I!Sum, I!Low, I!High, I!Two, I!Double, Low, High, Two, Double, K
====
