\* T <- AF makes INVARIANT T the action AF: refused, by AF's name.
---- MODULE invariant_replaced_action ----
EXTENDS Naturals
VARIABLE x
T == TRUE
AF == x' # 2
Init == x = 0
Next == x' = (x + 1) % 3
====
CONSTANT T <- AF
INIT Init
NEXT Next
INVARIANT T
