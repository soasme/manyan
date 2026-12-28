\* options: -coverage 60 -deadlock
\* A call through INSTANCE compared with a value: TLC evaluates the substituted
\* name and the argument once a call, so their lines do not stand out.
---- MODULE coverage_instance_call ----
EXTENDS Naturals
VARIABLES items, n
S == INSTANCE Shelf WITH box <- items
Init == items = <<1, 2, 3>> /\ n = 0
Next == \E k \in 1..2 : S!Weight(k) >= 0 /\ n < 2 /\ n' = n + 1 /\ items' = items
====
INIT Init
NEXT Next
