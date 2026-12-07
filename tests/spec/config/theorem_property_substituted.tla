---- MODULE theorem_property_substituted ----
\* A theorem through an instance that substitutes: its Spec is not the SPECIFICATION. (TLC's Github1394)
EXTENDS Theorems
A == INSTANCE Theorems WITH x <- x + 1
InstSmall == A!SpecSmall
====
SPECIFICATION Spec
PROPERTY InstSmall
