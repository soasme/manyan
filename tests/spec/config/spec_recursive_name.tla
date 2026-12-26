---- MODULE spec_recursive_name ----
\* A conjunct that is only itself is the same overflow.
EXTENDS Naturals
VARIABLE lamp
Blink == lamp' = 1 - lamp
Base == lamp = 0 /\ [][Blink]_lamp
RECURSIVE Again
Again == Again
Spec == Base /\ Again
====
SPECIFICATION Spec
