---- MODULE spec_recursive_conjunct ----
\* A conjunct of a specification that is a part of itself overflows
\* TLC's stack as it takes the specification apart.
EXTENDS Naturals
VARIABLE lamp
Blink == lamp' = 1 - lamp
Base == lamp = 0 /\ [][Blink]_lamp
RECURSIVE Again
Other == Again /\ SF_lamp(Blink)
Again == Other
Spec == Base /\ Again
====
SPECIFICATION Spec
