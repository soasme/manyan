---- MODULE instance_definition_substitution ----
\* CONSTANT I!D <- E replaces I!D, not D where its module uses it, as TLC.
\* (soasme/manyan#393)
EXTENDS Naturals, TLC
Spare == 12
Twice(n) == n * 10
Op(F(_)) == F(3)
Hall == INSTANCE Aisle
ASSUME PrintT(<<Hall!Seats, Hall!Uses, Hall!Double(2), Op(Hall!Double)>>)
VARIABLE lamp
Init == lamp = "off"
Next == UNCHANGED lamp
====
CONSTANT Hall!Seats <- Spare
CONSTANT Hall!Double <- Twice
INIT Init
NEXT Next
