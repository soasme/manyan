---- MODULE parametrized_instance_spec_action_wheel ----
EXTENDS Naturals
CONSTANT Size
VARIABLE hand
Start == hand = 0
Tick == hand' = (hand + 1) % Size
Spec == Start /\ [][Tick]_hand
====
