---- MODULE view_successor_violation ----
\* Under a VIEW that hides states, the successor is judged, and a violation
\* found (#839).
EXTENDS Naturals
VARIABLES face, lamp
Face == face
Boot == face = "f" /\ lamp = "off"
Cycle == face' = face /\ lamp' = (IF lamp = "off" THEN "dim" ELSE IF lamp = "dim" THEN "on" ELSE "off")
Run == Boot /\ [][Cycle]_<<face, lamp>>
Calm == [](lamp = "dim" => <>(lamp = "on"))
====
SPECIFICATION Run
PROPERTY Calm
VIEW Face
