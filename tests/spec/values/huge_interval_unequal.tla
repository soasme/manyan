---- MODULE huge_interval_unequal ----
\* TLC counts only the left interval of an equality where it is not empty, so
\* a small one and one past 32 bits compare (#854).
EXTENDS Integers, TLC
ASSUME PrintT((-3..3) # (-2147483647..2147483647))
ASSUME PrintT((-3..3) = (-2147483647..2147483647))
====
