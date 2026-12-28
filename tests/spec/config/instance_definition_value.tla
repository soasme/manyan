---- MODULE instance_definition_value ----
\* CONSTANT I!D = v gives I!D the value, not D where its module uses it, as
\* TLC. (soasme/manyan#393)
EXTENDS Naturals, TLC
Hall == INSTANCE Aisle
Wing == INSTANCE Aisle
ASSUME PrintT(<<Hall!Seats, Wing!Seats, Hall!Uses, Hall!Double(2)>>)
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
====
CONSTANT Hall!Seats = 8
CONSTANT Hall!Double(2) = 9
INIT Init
NEXT Next
