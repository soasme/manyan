---- MODULE RecLocal ----
\* A LOCAL definition of an operator declared RECURSIVE is its module's to
\* see, as SANY has it: Sum is no undefined name here.
EXTENDS Naturals, RecLocalM
ASSUME Sum(3) = 6
====
