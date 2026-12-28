---- MODULE cm_strict_shift ----
\* semantics: shiftR by its definition; TLC's shifts Java's 32-bit ints
\* (cm_strict_shift_tlc) (#1270).
\* options: -strict
EXTENDS Integers, Bitwise, TLC
ASSUME PrintT(<<shiftR(-5, 1), shiftR(1, 32)>>)
====
