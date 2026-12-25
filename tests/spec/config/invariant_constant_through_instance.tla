---- MODULE invariant_constant_through_instance ----
\* An invariant constant through an INSTANCE that replaces a variable by a constant: as TLC, warned of.
EXTENDS Naturals, TLC
CONSTANT Base
Part == INSTANCE Ruler WITH unit <- Base
VARIABLE n
Begin == n = 0
Move == n' = 1 - n
Fixed == Part!Triple = 12
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
INVARIANT Fixed
CONSTANT Base = 4
