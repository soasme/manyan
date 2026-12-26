---- MODULE CitesAssume ----
\* open:
\* A step that needs both an `ASSUME` it cites and a cited theorem.
EXTENDS Naturals, TLAPS

CONSTANT B
ASSUME BNat == B \in Nat

Half(n) == n \div 2

LEMMA Halved == ASSUME NEW n \in Nat PROVE Half(n + n) = n
  BY DEF Half

THEOREM Twice == Half(B + B) = B
  BY BNat, Halved
====
