---- MODULE finite_fcnset_huge_range ----
\* TLC counts the range to say whether S -> T is finite, and cannot one past
\* 32 bits (#875).
EXTENDS Integers, FiniteSets
ASSUME IsFiniteSet([{1} -> -7..2147483646])
====
