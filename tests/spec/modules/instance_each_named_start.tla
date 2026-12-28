---- MODULE instance_each_named_start ----
\* An instance of a quantified name, as a property, its initial predicate
\* named and taking no parameter.
VARIABLE door
Start == door = "shut"
Step == door = "shut" /\ door' = "open"
Whole == Start /\ [][Step]_door /\ WF_door(Step)
Watch(who) == INSTANCE Watcher_named WITH state <- door
All == \A who \in {"ann", "bo"} : Watch(who)!Behaviour
====
SPECIFICATION Whole
PROPERTY All
CHECK_DEADLOCK FALSE
