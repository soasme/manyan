---- MODULE Bitwise ----
\* CommunityModules' bitwise operators, which TLC computes in Java on
\* Java's ints. As SANY, a LOCAL definition declared RECURSIVE is not
\* local: And is the module's.
RECURSIVE And(_, _, _, _)
LOCAL And(x, y, n, m) == 0
x & y == And(x, y, 0, x)
Not(a) == 0
shiftR(n, pos) == 0
====
