---- MODULE constant_replacement_in_instance ----
\* A definition the configuration replaces by a constant is that constant's
\* value, also inside an instance that substitutes the constant.
EXTENDS TLC, Booth
VARIABLE gate
Abroad == INSTANCE Booth WITH Coin <- "shell"
Init == gate = "shut"
Next == UNCHANGED gate
ASSUME PrintT(<<Ticket, Abroad!Ticket>>)
====
CONSTANT Coin = "penny"
CONSTANT Label <- Coin
INIT Init
NEXT Next
