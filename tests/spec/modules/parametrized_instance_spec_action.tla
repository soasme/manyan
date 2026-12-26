\* The next-state action of a parametrized instance's specification has no definition to name it: no instance argument labels it.
---- MODULE parametrized_instance_spec_action ----
EXTENDS Naturals
VARIABLE pos
Wheel(size) == INSTANCE parametrized_instance_spec_action_wheel WITH Size <- size, hand <- pos
Spec == Wheel(3)!Spec
Low == pos < 2
====
SPECIFICATION Spec
INVARIANT Low
