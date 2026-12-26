---- MODULE action_location_constant ----
\* A constant definition named as an action is located where it is named (#846).
EXTENDS Naturals, TLC
VARIABLE lamp
Never == FALSE
Run == lamp = 0 /\ [][lamp' = 1 \/ Never]_lamp
Lines == PrintT({<<a.name, a.location.beginLine, a.location.beginColumn>> : a \in TLCGet("spec").actions})
====
SPECIFICATION Run
INVARIANT Lines
CHECK_DEADLOCK FALSE
