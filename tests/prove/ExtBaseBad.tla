---- MODULE ExtBaseBad ----
\* A module `ExtCite` and `ExtCiteBad` extend, with a theorem it cites.
EXTENDS Naturals, TLAPS

Half(n) == n \div 2

LEMMA Halved == ASSUME NEW n \in Nat PROVE Half(n + n) = n + 1
  BY DEF Half
====
