---- MODULE Above ----
EXTENDS Naturals, FiniteSets
CONSTANT K
\* Loops over its argument: the calls the engine keeps for arguments it has seen.
Count(S) == Cardinality({x \in S : x > K})
Sum(S) == LET F[T \in SUBSET S] == IF T = {} THEN 0 ELSE LET e == CHOOSE e \in T : TRUE IN e + F[T \ {e}]
          IN F[S]
====
