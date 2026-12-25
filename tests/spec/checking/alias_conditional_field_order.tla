---- MODULE alias_conditional_field_order ----
\* TLC keeps the order of the record an IF or a CASE chooses.
EXTENDS Naturals
VARIABLE age
Start == age = 0
Step == age' = age + 1
Young == age < 2
View == IF age > 0 THEN [years |-> age, age |-> 12 * age]
        ELSE [years |-> 0, age |-> 0]
====
INIT Start
NEXT Step
INVARIANT Young
ALIAS View
