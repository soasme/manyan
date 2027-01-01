\* options: -simulate num=1 -depth 3 -seed 7
---- MODULE simulate_fairness_property_subscript ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x /\ WF_(<<x, <<0>>[2]>>)(Next)
Prop == SF_(<<x, Head(<<>>)>>)((x' = x))
====
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
