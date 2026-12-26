---- MODULE CitesAssumeBad ----
\* open: Twice
\* The false variant of `CitesAssume`: only its theorem stays open.
EXTENDS Naturals, TLAPS

CONSTANT B
ASSUME BNat == B \in Nat

Half(n) == n \div 2

LEMMA Halved == ASSUME NEW n \in Nat PROVE Half(n + n) = n
  BY DEF Half

THEOREM Twice == Half(B + B) = B + 1
  BY BNat, Halved
====
