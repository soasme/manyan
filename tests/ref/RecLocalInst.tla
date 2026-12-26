---- MODULE RecLocalInst ----
\* So through an instance: SANY reads I!Sum.
EXTENDS Naturals
I == INSTANCE RecLocalM
ASSUME I!Sum(3) = 6
====
