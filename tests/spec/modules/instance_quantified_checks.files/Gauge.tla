---- MODULE Gauge ----
EXTENDS Naturals
VARIABLE mark
InRange == mark <= 2
OnlyUp == [][mark' > mark]_mark
====
