---- MODULE coverage_possible ----
\* -coverage prints a block for each _POSSIBLE predicate, as TLC's: of the
\* module it makes of them, _PossibleModule_N, and of _Possible's _Track,
\* the action-level ones among the action constraints.
\* options: -coverage 1 -fp 0
EXTENDS Naturals
VARIABLE n
Init == n \in 0..1
Next == n < 5 /\ n' = n + 1
AtLeastOneOfTheTwoInitialStatesHasBeenPassed == n >= 1
Zero == n = 0
Step == n' = 3
Small == n < 9
====
INIT Init
NEXT Next
_POSSIBLE AtLeastOneOfTheTwoInitialStatesHasBeenPassed Zero Step
CONSTRAINT Small
CHECK_DEADLOCK FALSE
