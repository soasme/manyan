---- MODULE card_empty_field_tlc ----
\* As TLC, Cardinality of a record set asks each field whether it is empty,
\* in order, and fails at Nat \ {0}, which it cannot enumerate, though the
\* next field is empty (upstream EmptySetEqAssume). As -strict: card_empty_field.
EXTENDS Naturals, FiniteSets, TLC
ASSUME PrintT(0 = Cardinality([n1 : (Nat \ {0}), n2 : {}]))
====
