---- MODULE fingerprint_record_set_cup_deep ----
\* (tlc-021) A set \cup a record in the third state (tlaplus#815): TLC bug(5)
\* and the state, as it is defined, exit 1.
\* options: -deadlock
EXTENDS Naturals
VARIABLES x, n
Init == x = {[field |-> "value1"]} /\ n = 0
Next == /\ n < 2
        /\ n' = n + 1
        /\ x' = IF n = 1 THEN {[field |-> "value2"]} \cup [field |-> "value3"]
                ELSE {[field |-> "value2"]}
====
INIT Init
NEXT Next
