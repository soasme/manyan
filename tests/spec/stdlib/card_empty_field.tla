---- MODULE card_empty_field ----
\* semantics: A record set with an empty field is empty, whatever its other
\* fields are, so its cardinality is 0 (Specifying Systems 16.1.9; a set is
\* finite if it is empty). TLC asks the fields in order and fails at
\* Nat \ {0}. As TLC: card_empty_field_tlc.
\* options: -strict
EXTENDS Naturals, FiniteSets, TLC
ASSUME PrintT(0 = Cardinality([n1 : (Nat \ {0}), n2 : {}]))
====
