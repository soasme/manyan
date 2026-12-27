---- MODULE InstLocalLib ----
EXTENDS Naturals
CONSTANT d
VARIABLE v
LOCAL Helper == 41
Pub(x) == x + Helper + d
Bump == v' = Pub(v) - 41
====
