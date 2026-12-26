---- MODULE instance_each_inline_start ----
\* An instance of a quantified name, as a property: its initial predicate
\* written inline, and fairness quantified inside it.
VARIABLE door
Start == door = "shut"
Step == door = "shut" /\ door' = "open"
Whole == Start /\ [][Step]_door /\ WF_door(Step)
Watch(who) == INSTANCE Watcher_inline WITH state <- door
All == \A who \in {"ann", "bo"} : Watch(who)!Behaviour
====
SPECIFICATION Whole
PROPERTY All
CHECK_DEADLOCK FALSE
