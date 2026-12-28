---- MODULE instance_parameter_fairness ----
\* An instance with a parameter under fairness, its recursive operator read
\* through two substitutions.
EXTENDS Naturals, TLC
VARIABLE berth
Boat(plan) == INSTANCE Ferry WITH Routes <- plan, dock <- berth
Both == [d \in {"north", "south", "isle"} |->
           IF d = "north" THEN {"south", "isle"} ELSE {"north"}]
Oneway == [d \in {"north", "south", "isle"} |->
             IF d = "north" THEN {"south"} ELSE IF d = "south" THEN {"isle"} ELSE {"north"}]
ASSUME PrintT(<<Boat(Both)!Visit({"south"}, 1), Boat(Oneway)!Visit({"south"}, 2)>>)
Init == Boat(Both)!Moored
Next == Boat(Both)!Sail
Spec == Init /\ [][Next]_berth /\ WF_berth(Next)
Returns == []<>(berth = "north")
ReachesIsle == []<>(berth = "isle")
====
SPECIFICATION Spec
PROPERTY Returns
PROPERTY ReachesIsle
