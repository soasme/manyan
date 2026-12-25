---- MODULE possible_counts_postcondition ----
\* A POSTCONDITION reads the _POSSIBLE predicates' counts through _Possible's
\* _Counts, as TLC. (soasme/manyan#405)
EXTENDS Naturals, TLC, _Possible
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Reached == x = 2
Passed == x > 0
PostCondition == PrintT(_Counts) /\ _Counts["Reached"] = 1 /\ _Counts["Passed"] = 3
====
SPECIFICATION Spec
_POSSIBLE Reached Passed
POSTCONDITION PostCondition
CHECK_DEADLOCK FALSE
