---- MODULE init_leaves_variable_unset ----
VARIABLES owl, moth
Init == owl = "asleep"
Next == UNCHANGED <<owl, moth>>
Calm == owl = "asleep"
====
INIT Init
NEXT Next
