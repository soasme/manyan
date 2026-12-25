---- MODULE spec_false_instance_variable ----
\* An instance replaces its variable by a number, so what it defines from it
\* is a constant: a FALSE conjunct of the specification, not a part of the
\* initial predicate.
EXTENDS Naturals
VARIABLE lamp
G == INSTANCE Gauge WITH mark <- 3
Off == lamp = 0
Keep == Off /\ [][UNCHANGED lamp]_lamp
High == G!Double > 9
Run == Keep /\ High
====
SPECIFICATION Run
