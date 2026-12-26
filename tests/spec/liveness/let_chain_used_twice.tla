---- MODULE let_chain_used_twice ----
\* Each LET definition uses the one before it twice: the property's level is
\* found walking each once, not twice at every level. (#961)
EXTENDS Naturals
VARIABLE tick
Init == tick = 0
Next == tick' = tick
Spec == Init /\ [][Next]_tick
Holds == LET Rung0 == tick = 0
             Rung1 == Rung0 \/ Rung0
             Rung2 == Rung1 \/ Rung1
             Rung3 == Rung2 \/ Rung2
             Rung4 == Rung3 \/ Rung3
             Rung5 == Rung4 \/ Rung4
             Rung6 == Rung5 \/ Rung5
             Rung7 == Rung6 \/ Rung6
             Rung8 == Rung7 \/ Rung7
             Rung9 == Rung8 \/ Rung8
             Rung10 == Rung9 \/ Rung9
             Rung11 == Rung10 \/ Rung10
             Rung12 == Rung11 \/ Rung11
             Rung13 == Rung12 \/ Rung12
             Rung14 == Rung13 \/ Rung13
             Rung15 == Rung14 \/ Rung14
             Rung16 == Rung15 \/ Rung15
             Rung17 == Rung16 \/ Rung16
             Rung18 == Rung17 \/ Rung17
             Rung19 == Rung18 \/ Rung18
             Rung20 == Rung19 \/ Rung19
             Rung21 == Rung20 \/ Rung20
             Rung22 == Rung21 \/ Rung21
             Rung23 == Rung22 \/ Rung22
             Rung24 == Rung23 \/ Rung23
             Rung25 == Rung24 \/ Rung24
             Rung26 == Rung25 \/ Rung25
             Rung27 == Rung26 \/ Rung26
             Rung28 == Rung27 \/ Rung27
         IN <>Rung28
====
SPECIFICATION Spec
PROPERTY Holds
