---- MODULE Lib ----
EXTENDS Integers
Max(S) == CHOOSE x \in S : \A y \in S : x >= y
====
