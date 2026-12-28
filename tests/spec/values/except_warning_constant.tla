\* A constant definition's EXCEPT outside the domain is warned of once: the constant is computed once.
---- MODULE except_warning_constant ----
EXTENDS Naturals, TLC, Sequences
VARIABLE v
Row == <<1>>
Beyond == [Row EXCEPT ![3] = 7]
ASSUME PrintT(Beyond)
Init == v = 0
Next == UNCHANGED v
====
INIT Init
NEXT Next
