---- MODULE instance_nested_level ----
\* A variable substituted through two instances counts in a definition's
\* level only where it is used: the assumption is a constant's. (#817)
EXTENDS Naturals
VARIABLE y
---- MODULE Leaf ----
EXTENDS Naturals
VARIABLE v
Plus(p, q) == p + q
====
---- MODULE MidCase ----
EXTENDS Naturals
VARIABLE w
O == INSTANCE Leaf WITH v <- w
Sum(p, q) == O!Plus(p, q)
====
N == INSTANCE MidCase WITH w <- y
ASSUME N!Sum(1, 2) = 3
Start == y = 0
Step == UNCHANGED y
====
INIT Start
NEXT Step
CHECK_DEADLOCK FALSE
