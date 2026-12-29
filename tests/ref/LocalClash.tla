---- MODULE LocalClash ----
\* A name a LOCAL INSTANCE makes is hidden from the module extending the
\* one that has it, so this module defines its own Zero.
EXTENDS LocalClashLib
VARIABLE x
Zero == 5
Init == x = Pub
Next == x' = x
Inv == x + Zero = 12
====
