---- MODULE ConstantTwice ----
EXTENDS Naturals
CONSTANTS Top, Start
Low == 1
High == 3
VARIABLE n
Init == n = Start
Next == n < Top /\ n' = n + 1
====
