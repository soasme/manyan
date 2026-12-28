---- MODULE possible_before_postcondition ----
\* An unwitnessed _POSSIBLE predicate is reported before the POSTCONDITION is evaluated, as TLC does.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Never == x = 1
Post == TLCGet("generated") < 0
====
INIT Init
NEXT Next
_POSSIBLE Never
POSTCONDITION Post
