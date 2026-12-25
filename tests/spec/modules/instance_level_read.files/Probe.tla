---- MODULE Probe ----
EXTENDS Naturals, TLC
VARIABLE mark
Depth == TLCGet("level")
Deeper == Depth + 0
====
