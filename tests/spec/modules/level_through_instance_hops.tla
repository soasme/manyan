---- MODULE level_through_instance_hops ----
\* An operator of one instance, whose argument a module constant takes, so
\* at most a constant, given to another instance that applies it to a
\* variable: a level error at the call, as SANY. (#816)
EXTENDS Naturals, Sequences
VARIABLE tick
Carry(Rel(_)) == INSTANCE Sifter WITH Test <- Rel
Gauge(n) == INSTANCE Meter WITH ceiling <- n, reading <- tick
Init == tick = 0
Next == tick' = tick
Fine == Carry(Gauge!Within)!Sifted(<<tick>>) = <<tick>>
====
INIT Init
NEXT Next
INVARIANT Fine
