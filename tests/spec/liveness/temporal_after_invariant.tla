---- MODULE temporal_after_invariant ----
\* After an invariant violation the temporal checks still stop at the finite
\* counterexample they have, as TLC: here the property is false at once.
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
PROPERTY Wanted
