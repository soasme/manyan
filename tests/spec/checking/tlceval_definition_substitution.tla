---- MODULE tlceval_definition_substitution ----
\* A constant the configuration replaces with a definition reading
\* TLCEvalDefinition: no error of the configuration, and nothing is kept, so
\* N follows the level and C is violated in the third state (#1330).
EXTENDS TLC, TLCExt, Naturals
VARIABLE x
CONSTANTS M, N
E == 2
D == TLCGet("level")
J == TLCEvalDefinition("E")
K == TLCEvalDefinition("D")
Init == x = 0
Next == x < 4 /\ x' = x + 1
P == PrintT(<<x, M, N>>)
C == N < 3
====
CONSTANTS
    M <- J
    N <- K
INIT Init
NEXT Next
INVARIANT P C
CHECK_DEADLOCK FALSE
