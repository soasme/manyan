---- MODULE alias_case_field_order ----
\* TLC keeps the order of the record an IF or a CASE chooses.
EXTENDS Naturals
VARIABLE age
Start == age = 0
Step == age' = age + 1
Young == age < 2
View == CASE age > 0 -> [years |-> age, age |-> 12 * age]
          [] OTHER -> [years |-> 0, age |-> 0]
====
INIT Start
NEXT Step
INVARIANT Young
ALIAS View
