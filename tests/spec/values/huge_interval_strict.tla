---- MODULE huge_interval_strict ----
\* options: -strict
\* semantics: a huge interval equals itself, and no interval with other bounds
EXTENDS Integers, TLC
H == -2147483647..2147483647
ASSUME PrintT(<<H = H, H = (-3..3), {H} = {H}>>)
====
