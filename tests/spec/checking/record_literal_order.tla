---- MODULE record_literal_order ----
\* options: -workers 1
\* A record literal prints its fields as written, though the names were met in
\* another order, until TLC normalizes the value, as a constant definition's.
EXTENDS Integers, TLC
VARIABLE cfg
Seen == [high |-> 0, low |-> 0]
Box == [low |-> 1, high |-> 2]
Cube(n) == [low |-> n, high |-> 2]
Tag == ToString([low |-> 7, high |-> 2])
ASSUME PrintT(ToString([low |-> 1, high |-> 2]))
ASSUME PrintT(Cube(1))
ASSUME ToString(Cube(3)) = "[low |-> 3, high |-> 2]"
ASSUME PrintT(Box)
ASSUME PrintT(ToString(Box))
ASSUME PrintT(Tag)
ASSUME PrintT(<<Cube(1) = [high |-> 2, low |-> 1], Cube(1).low>>)
ASSUME PrintT({Cube(1), Cube(2)})
ASSUME PrintT([Cube(1) EXCEPT !.low = 9])
Init == cfg = Cube(1)
Next == UNCHANGED cfg
Inv == PrintT(cfg) /\ PrintT(ToString(Cube(5)))
====
INIT Init
NEXT Next
INVARIANT Inv
