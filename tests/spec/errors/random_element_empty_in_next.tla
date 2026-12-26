---- MODULE random_element_empty_in_next ----
\* RandomElement of an empty set in Next ends as in TLC, exit 75 (#837). TLC
\* words it as the Java exception it throws there.
\* semantics: TLC prints "Index 0 out of bounds for length 0"; the message is Manyan's.
EXTENDS Naturals, TLC
VARIABLE v
Init == v = 0
Next == v' = RandomElement({})
====
INIT Init
NEXT Next
