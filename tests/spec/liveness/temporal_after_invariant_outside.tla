---- MODULE temporal_after_invariant_outside ----
\* So too where the violating state is outside the model.
EXTENDS Integers
VARIABLE lamp
Off == lamp = 0
Cycle == lamp' = (lamp + 1) % 3
Run == Off /\ [][Cycle]_lamp
Dim == lamp < 1
Never == 1 < 0
Wanted == IF lamp = 0 THEN (Never /\ [][lamp' = lamp]_lamp) ELSE []FALSE
====
SPECIFICATION Run
INVARIANT Dim
CONSTRAINT Dim
PROPERTY Wanted
