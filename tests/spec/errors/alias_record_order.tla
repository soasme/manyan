---- MODULE alias_record_order ----
\* The order in which a trace prints the fields of an ALIAS record.
EXTENDS Naturals
VARIABLE age
Start == age = 0
Step == age' = age + 1
Young == age < 2
View == [years |-> age, age |-> 12 * age]
====
INIT Start
NEXT Step
INVARIANT Young
ALIAS View
