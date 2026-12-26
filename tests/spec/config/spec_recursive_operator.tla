---- MODULE spec_recursive_operator ----
\* TLC does not take apart a call of a recursive operator with arguments:
\* this one, never needed without a property, ends the check in peace.
EXTENDS Naturals
VARIABLE lamp
Blink == lamp' = 1 - lamp
Base == lamp = 0 /\ [][Blink]_lamp
RECURSIVE Fair(_)
Fair(n) == Fair(n + 1) /\ SF_lamp(Blink)
Spec == Base /\ Fair(0)
====
SPECIFICATION Spec
