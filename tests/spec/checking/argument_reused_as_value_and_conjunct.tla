\* An argument evaluated as a value, then used as a conjunct, is its value
\* then, as TLC's LazyValue is: a disjunction is not generated twice.
---- MODULE argument_reused_as_value_and_conjunct ----
EXTENDS Naturals
VARIABLE tick
Begin == tick = 7
Once(flag) == flag = TRUE /\ flag /\ UNCHANGED tick
Move == Once(tick = 7 \/ tick > 1)
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
