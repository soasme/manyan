---- MODULE union_too_big_printed ----
\* A union with a set too big to enumerate is printed as its definition, as TLC does.
EXTENDS Naturals, TLC
VARIABLE heap
Begin == heap = {7} \cup SUBSET (SUBSET (1..45))
Move == UNCHANGED heap
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
