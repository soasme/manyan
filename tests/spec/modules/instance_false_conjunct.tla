---- MODULE instance_false_conjunct ----
\* A constant FALSE conjunct of the specification through an instance with a
\* parameter.
EXTENDS Naturals
VARIABLE coin
Room(n) == INSTANCE Capacity WITH seats <- n
Never == coin = 0 /\ [][coin' = coin]_coin /\ Room(2)!Fits(5)
====
SPECIFICATION Never
