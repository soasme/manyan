---- MODULE instance_quantified_checks ----
\* A quantified instance as an invariant and as an action property; the second
\* shelf's gauge leaves its range.
EXTENDS Naturals
VARIABLES upper, lower
Shelf(s) == INSTANCE Gauge WITH mark <- IF s = "upper" THEN upper ELSE lower
Init == upper = 0 /\ lower = 1
Next == \/ upper < 2 /\ upper' = upper + 1 /\ UNCHANGED lower
        \/ lower < 3 /\ lower' = lower + 1 /\ UNCHANGED upper
EveryRange == \A s \in {"upper", "lower"} : Shelf(s)!InRange
EveryRise == \A s \in {"upper", "lower"} : Shelf(s)!OnlyUp
====
INIT Init
NEXT Next
INVARIANT EveryRange
PROPERTY EveryRise
CHECK_DEADLOCK FALSE
