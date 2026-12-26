---- MODULE random_element_empty_interval ----
\* RandomElement of an empty interval: TLC draws an index of it all the
\* same, and its Java exception is the error, exit 75 (#837).
EXTENDS Integers, TLC
VARIABLE turn
Init == turn = 10
Next == turn' = IF turn < 12 THEN turn + 1 ELSE RandomElement(1..0)
====
INIT Init
NEXT Next
