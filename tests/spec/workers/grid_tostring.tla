---- MODULE grid_tostring ----
\* Successors of levels the workers expand hold strings ToString makes,
\* which no state held before: the workers make them themselves.
EXTENDS Naturals, TLC
VARIABLES x, y, z, s
Init == x = 0 /\ y = 0 /\ z = 0 /\ s = "0"
Up(v) == v < 20 /\ v' = v + 1
Next == /\ \/ Up(x) /\ UNCHANGED <<y, z>>
           \/ Up(y) /\ UNCHANGED <<x, z>>
           \/ Up(z) /\ UNCHANGED <<x, y>>
        /\ s' = ToString(x' * 10000 + y' * 100 + z')
Fresh == s # "191817"
====
INIT Init
NEXT Next
INVARIANT Fresh
