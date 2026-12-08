---- MODULE set_map_membership_body ----
\* (apalache-printer-006, apalache-printer-010) A set map whose body starts
\* with a membership keeps its parentheses: without them it is a filter, or
\* SANY's "Form {a \in b : c \in d} is not allowed".
EXTENDS Integers
Direct == {(y \in {1}) : y \in {2}}
Negated == {((~FALSE) \in {TRUE}) : y \in {3}}
Sum == {((y + 0) \in {1}) : y \in {2}}
Tuple == {(<<y, 1>> \in {<<2, 1>>}) : y \in {2}}
Equiv == {((y \in {1}) <=> FALSE) : y \in {2}}
Or == {(y \in {1}) \/ TRUE : y \in {2}}
And == {((y \in {1}) /\ TRUE) : y \in {2}}
Two == {(y \in {1}) : y \in {2}, z \in {3}}
Bound == {(y \in {1}) : <<y, z>> \in {<<2, 3>>}}
Filter == {y \in {1, 2} : y \in {2}}
====
