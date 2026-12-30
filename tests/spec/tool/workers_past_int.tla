---- MODULE workers_past_int ----
\* -workers past int is refused, not cut to its low bits (#1684).
\* options: -workers 4294967298
\* semantics: TLC refuses it too, in its own words and with its usage.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
