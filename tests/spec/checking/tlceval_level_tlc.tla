---- MODULE tlceval_level_tlc ----
\* TLC computes a TLCEval of a constant outside any binding once, at level 1,
\* and keeps it (#1293). -strict: tlceval_level.
EXTENDS TLC, Naturals
VARIABLES x, y
E == TLCEval(TLCGet("level"))
Id(v) == TLCEval(v)
Init == x = 0 /\ y = 0
Next == x < 4 /\ x' = x + 1 /\ y' = E
Spec == Init /\ [][Next]_<<x, y>>
P == PrintT(<<x, y, E, TLCEval(TLCGet("level")), Id(TLCGet("level")), TLCEval(x),
               LET a == x IN TLCEval(TLCGet("level")), IF x = 3 THEN TLCEval(TLCGet("level")) ELSE 0>>)
C == TLCEval(TLCGet("level")) < 3
====
SPECIFICATION Spec
INVARIANT P C
CHECK_DEADLOCK FALSE
