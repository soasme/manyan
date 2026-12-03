---- MODULE cup_fcnset_infinite ----
\* S \cup T fails as "not both enumerable" only for a set TLC cannot
\* enumerate at all, as STRING; [STRING -> {1}] it enumerates, and fails
\* there, as a function set over a domain it cannot enumerate.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' \in [STRING -> {1}] \union {1}
====
INIT Init
NEXT Next
