---- MODULE property_recursive_name ----
\* A property that is only itself overflows TLC's stack too.
EXTENDS Naturals
VARIABLE lamp
Blink == lamp' = 1 - lamp
Base == lamp = 0 /\ [][Blink]_lamp
RECURSIVE Again
Again == Again
====
SPECIFICATION Base
PROPERTY Again
