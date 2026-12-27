---- MODULE coverage_temporal ----
\* options: -coverage 1 -fp 0
\* Coverage with temporal properties: TLC takes the actions again where its
\* tableau's graph meets a state anew, and counts them there too; and it
\* reports the internal invariant of PROPERTY []P (#1299).
EXTENDS Naturals
VARIABLES x, y
Up == x < 3 /\ x' = x + 1 /\ y' = y
Back == x = 3 /\ x' = 0 /\ y' = y
Flip == y' = 1 - y /\ x' = x
Sys == Up \/ Back
Spec == x = 0 /\ y = 0 /\ [][Sys \/ Flip]_<<x,y>> /\ WF_<<x,y>>(Sys)
Live == (x = 1) ~> (x = 3)
Safe == [](x < 4)
====
SPECIFICATION Spec
PROPERTY Live Safe
