---- MODULE negate_overflow ----
EXTENDS Integers, TLC
ASSUME PrintT(-(-2147483647 - 1))
====
