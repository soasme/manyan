---- MODULE random_element_of_string ----
EXTENDS Naturals, TLC
VARIABLE d
Begin == d = RandomElement("abc")
Move == UNCHANGED d
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
