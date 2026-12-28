\* T <- BF makes PROPERTY T a state-level formula, and TLC warns of it.
---- MODULE property_replaced_state ----
EXTENDS Naturals
VARIABLE x
T == TRUE
BF == x # 2
Init == x = 0
Next == x' = (x + 1) % 3
====
CONSTANT T <- BF
INIT Init
NEXT Next
PROPERTY T
