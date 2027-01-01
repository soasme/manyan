---- MODULE ActCdotOpen ----
\* A \cdot B where A leaves y with no value: manyan-sem says unknown, not a value
\* for y that B might need. TLC does not support \cdot, so only manyan-sem answers it.
EXTENDS Naturals
VARIABLES x, y
Inc == x' = x + 1
Init == x = 0 /\ y = 0
Next == Inc \cdot (x' = x /\ y' = y + 1)
Spec == Init /\ [][Next]_<<x, y>>
====
