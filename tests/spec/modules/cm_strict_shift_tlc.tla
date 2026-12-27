---- MODULE cm_strict_shift_tlc ----
\* TLC's override, kept without -strict (#1270).
EXTENDS Integers, Bitwise, TLC
ASSUME PrintT(<<shiftR(-5, 1), shiftR(1, 32)>>)
====
