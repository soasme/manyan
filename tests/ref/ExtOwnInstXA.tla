---- MODULE ExtOwnInstXA ----
EXTENDS Naturals
VARIABLE v
J == INSTANCE ExtOwnInstCell WITH w <- v
Init == v = 0
Next == J!Next3
====
