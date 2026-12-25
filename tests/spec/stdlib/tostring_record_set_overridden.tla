---- MODULE tostring_record_set_overridden ----
\* ToString of a record set counts each field, in order, before it finds an
\* empty one, and fails at Nat (upstream EmptySetEqAssume).
EXTENDS Naturals, TLC
ASSUME PrintT(ToString([n1 : Nat, n2 : {}]))
====
