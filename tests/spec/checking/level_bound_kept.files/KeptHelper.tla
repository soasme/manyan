---- MODULE KeptHelper ----
EXTENDS Naturals, TLC
Shown == PrintT(<<"shown">>) /\ \A x \in {1, 2} : x > 0
Pure == {x \in 0..20 : x % 3 = 0}
====
