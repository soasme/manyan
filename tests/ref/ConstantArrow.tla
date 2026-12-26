---- MODULE ConstantArrow ----
CONSTANTS C, E, F(_), G(_)
D == 2
H(a) == 7
VARIABLE x
Init == x = <<C, E, F(1), G(1)>>
Next == UNCHANGED x
Inv == x = <<2, 2, 7, 5>>
====
