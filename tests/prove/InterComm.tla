---- MODULE InterComm ----
\* open:
\* An operator no DEF opens takes the same value of two sets with the same members.
EXTENDS Integers, TLAPS
CONSTANT F(_)
THEOREM Comm == \A A, B \in SUBSET Int : F(A \cap B) = F(B \cap A)
  OBVIOUS
====
