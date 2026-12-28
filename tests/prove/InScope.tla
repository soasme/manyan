---- MODULE InScope ----
\* rejects: a, which Dbl binds where InScope has it already
\* SANY refuses a definition whose parameter is a name the module defines: a
\* plain module is refused as one with instances is, not read as written.
EXTENDS Naturals
a == 2
Dbl(a) == a + a
THEOREM T == Dbl(3) = 6 BY DEF Dbl
====
