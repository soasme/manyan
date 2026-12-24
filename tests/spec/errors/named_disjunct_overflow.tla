---- MODULE named_disjunct_overflow ----
\* A definition of no parameters that reads variables only under an operator
\* whose standard body ignores them (a*b == TRUE) is no constant to TLC: as
\* an action's conjunct, every disjunct of it is evaluated.
EXTENDS Integers
VARIABLES rows, cols
Start == rows = 70000 /\ cols = 90000
Ready == TRUE \/ rows * cols = 0
Swap == Ready /\ rows' = cols /\ cols' = rows
====
INIT Start
NEXT Swap
