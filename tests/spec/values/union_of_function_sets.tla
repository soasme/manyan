\* A union of sets of functions, as of records: each element in both is
\* generated twice.
---- MODULE union_of_function_sets ----
EXTENDS Naturals
VARIABLE plan
Begin == plan = <<0, 0>>
Move == plan' \in [1..2 -> {0}] \cup [1..2 -> {0, 1}]
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
