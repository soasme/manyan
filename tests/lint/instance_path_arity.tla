---- MODULE instance_path_arity ----
\* A wrong number of arguments of an instance in a path names the path up to it, as SANY.
EXTENDS Naturals
---- MODULE Frame ----
CONSTANT side
total == side
Add(k) == side + k
    ====
---- MODULE Outer ----
---- MODULE Frame2 ----
CONSTANT s2
t2 == s2
    ====
Box2(a, b) == INSTANCE Frame2 WITH s2 <- a
Plain == INSTANCE Frame2 WITH s2 <- 1
    ====
Box(a, b) == INSTANCE Frame WITH side <- a
W1 == Box!total
W2 == Box(1)!total
W3 == Box(1, 2, 3)!total
W4 == Box(1, 2)!Add
W5 == Box(1, 2)!Add(1, 2)
W6 == Box!Add(1)
Plain1 == INSTANCE Frame WITH side <- 1
W7 == Plain1!Add
W8 == Plain1!Add(1, 2)
W9 == Plain1(3)!Add(1)
====
