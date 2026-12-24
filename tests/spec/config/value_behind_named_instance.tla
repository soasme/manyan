---- MODULE value_behind_named_instance ----
\* The configuration's Name = value for a definition: a named instance's
\* qualified reference keeps the module's own, which the module's other
\* definitions do not.
EXTENDS Naturals, TLC
INSTANCE Tariff
Desk == INSTANCE Tariff
ASSUME PrintT(<<Fee, Waived, Due>>)
ASSUME PrintT(<<Desk!Fee, Desk!Waived, Desk!Due>>)
VARIABLE seen
Init == seen = <<Fee, Desk!Fee, Waived, Desk!Waived>>
Next == UNCHANGED seen
Show == PrintT(seen)
====
CONSTANT Fee = 12
CONSTANT Waived = TRUE
INIT Init
NEXT Next
INVARIANT Show
CHECK_DEADLOCK FALSE
