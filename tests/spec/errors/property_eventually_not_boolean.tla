---- MODULE property_eventually_not_boolean ----
VARIABLE light
Init == light = "green"
Next == light' = IF light = "green" THEN "red" ELSE "green"
Cycle == Init /\ [][Next]_light
Someday == <>({light})
====
SPECIFICATION Cycle
PROPERTY Someday
