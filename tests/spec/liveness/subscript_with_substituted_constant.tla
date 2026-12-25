---- MODULE subscript_with_substituted_constant ----
\* As TLC, warn that a subscript with a literal cannot be determined.
EXTENDS Naturals
VARIABLE hand
Dial == INSTANCE Wheel WITH spoke <- hand, Spokes <- 4
Turning == Dial!Rolls
====
SPECIFICATION Turning
