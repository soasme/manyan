---- MODULE InterCommBad ----
\* open: Comm
\* ... but not of a set and its union with another.
EXTENDS Integers, TLAPS
CONSTANT F(_)
THEOREM Comm == \A A, B \in SUBSET Int : F(A \cap B) = F(A \cup B)
  OBVIOUS
====
