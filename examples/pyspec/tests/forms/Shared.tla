---- MODULE Shared ----
EXTENDS Naturals
VARIABLE steps
Max == 5
Tick == steps < Max /\ steps' = steps + 1
====
