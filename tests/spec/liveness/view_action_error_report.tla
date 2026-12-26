---- MODULE view_action_error_report ----
\* As view_error_report, the error in an action.
EXTENDS Sequences
VARIABLE door
Face == "same"
Push == door = "shut" /\ door' = "ajar"
Run == door = "shut" /\ [][Push]_door /\ WF_door(Push)
Truthy == []<><<Head(IF door' = "ajar" THEN <<>> ELSE <<FALSE>>)>>_door
====
SPECIFICATION Run
PROPERTY Truthy
VIEW Face
CHECK_DEADLOCK FALSE
