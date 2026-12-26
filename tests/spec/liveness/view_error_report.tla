---- MODULE view_error_report ----
\* Under a VIEW that hides states, an error on a successor's predicate is
\* reported with its positions and behavior, as TLC (#841).
EXTENDS Sequences
VARIABLE door
Face == "same"
Push == door = "shut" /\ door' = "ajar"
Run == door = "shut" /\ [][Push]_door /\ WF_door(Push)
Truthy == <>(Head(IF door = "ajar" THEN <<>> ELSE <<FALSE>>))
====
SPECIFICATION Run
PROPERTY Truthy
VIEW Face
CHECK_DEADLOCK FALSE
