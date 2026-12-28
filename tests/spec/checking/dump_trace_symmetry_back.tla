\* options: -dumpTrace json trace.json -deadlock
\* Under SYMMETRY the cycle of a liveness counterexample closes on a state
\* that is a permutation of the successor.  The action -dumpTrace records for
\* that step must have the arguments that are enabled where it is taken.
---- MODULE dump_trace_symmetry_back ----
EXTENDS TLC
CONSTANTS x, y
VARIABLE lamp
Lamps == {x, y}
Sym == Permutations(Lamps)
Light(l) == lamp[l] = "off" /\ lamp' = [lamp EXCEPT ![l] = "on"]
Fade(l) == lamp[l] = "on" /\ lamp' = [lamp EXCEPT ![l] = "dim"]
Douse(l) == lamp[l] = "dim" /\ lamp' = [lamp EXCEPT ![l] = "off"]
Next == \E l \in Lamps : Light(l) \/ Fade(l) \/ Douse(l)
Init == lamp = [l \in Lamps |-> "off"]
Spec == Init /\ [][Next]_lamp /\ WF_lamp(Next)
Recovers == \A l \in Lamps : (lamp[l] = "on") ~> (lamp[l] = "off")
OftenOff == \A l \in Lamps : []<>(lamp[l] = "off")
Trivial == (lamp = lamp) ~> (lamp = lamp)
====
CONSTANTS x = x
          y = y
SYMMETRY Sym
SPECIFICATION Spec
PROPERTY Recovers
PROPERTY OftenOff
PROPERTY Trivial
