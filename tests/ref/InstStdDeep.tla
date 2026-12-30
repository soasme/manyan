---- MODULE InstStdDeep ----
\* The module instanced here has its own Len and instances InstStdN: which Len
\* InstStdN reads is not for the root to rename, so the model is unknown.
EXTENDS Naturals
VARIABLE x
I == INSTANCE InstStdDeepA
Init == x = I!G
Next == x' = x
Inv == x = 2
====
