---- MODULE instance_nested_path_arity ----
\* A wrong number of arguments of an instance in a path names the path up to it, as SANY.
EXTENDS Naturals
---- MODULE Frame ----
CONSTANT side
total == side
Add(k) == side + k
    ====
---- MODULE Outer ----
EXTENDS Naturals
---- MODULE Frame2 ----
CONSTANT s2
t2 == s2
    ====
Box2(a, b) == INSTANCE Frame2 WITH s2 <- a
Plain == INSTANCE Frame2 WITH s2 <- 1
    ====
O1 == INSTANCE Outer
W1 == O1!Box2!t2
W2 == O1!Box2(1)!t2
W3 == O1!Plain!t2
W4 == O1!Plain(1)!t2
O2(x) == INSTANCE Outer
W5 == O2!Box2(1,2)!t2
W6 == O2(1)!Box2!t2
W7 == O2(1)!Box2(1, 2, 3)!t2
====
