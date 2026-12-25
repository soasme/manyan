---- MODULE instance_spec_action_name ----
\* The behavior spec is a parametrized instance's: as TLC, its action takes no arguments.
\* The behavior spec is an instance's, the instance taking a parameter.
EXTENDS Naturals
VARIABLE total
Adder(amount) == INSTANCE Counter WITH c <- total, inc <- amount
Run == Adder(4)!Behaviour
Under == total < 7
====
SPECIFICATION Run
INVARIANT Under
