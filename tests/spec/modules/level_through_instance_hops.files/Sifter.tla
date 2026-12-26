---- MODULE Sifter ----
EXTENDS Sequences
CONSTANT Test(_)
Sifted(row) == SelectSeq(row, Test)
====
