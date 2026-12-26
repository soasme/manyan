---- MODULE constant_given_twice ----
\* A constant replaced twice, and one given a value twice: the later holds.
EXTENDS TLC
CONSTANTS Flavour, Size
Plain == "plain"
Sweet == "sweet"
Sour == "sour"
ASSUME PrintT(Flavour)
ASSUME PrintT(Size)
VARIABLE cup
Init == cup = Flavour
Next == UNCHANGED cup
====
CONSTANT Flavour <- Sweet
CONSTANT Flavour <- Sour
CONSTANT Size = "small"
CONSTANT Size = "large"
INIT Init
NEXT Next
