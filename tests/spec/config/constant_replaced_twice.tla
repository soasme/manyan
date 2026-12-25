---- MODULE constant_replaced_twice ----
\* The same name replaced twice: the later replacement holds.
EXTENDS TLC
CONSTANT Flavour
Plain == "plain"
Sweet == "sweet"
Sour == "sour"
ASSUME PrintT(Flavour)
VARIABLE cup
Init == cup = Flavour
Next == UNCHANGED cup
====
CONSTANT Flavour <- Sweet
CONSTANT Flavour <- Sour
INIT Init
NEXT Next
