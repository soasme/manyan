---- MODULE constant_nested_values ----
\* Constants given as sets of sets, the empty set, the empty string and
\* both Booleans.
EXTENDS FiniteSets, TLC
CONSTANTS Shelves, Nothing, Titles, Lamps
ASSUME PrintT(<<Shelves, Nothing, Titles, Lamps>>)
ASSUME Cardinality(Shelves) = 3 /\ {} \in Shelves /\ "" \in Titles
ASSUME Lamps = BOOLEAN /\ Nothing = {}
====
CONSTANT Shelves = {{atlas, fable}, {primer}, {}}
CONSTANTS
  Nothing = {}
  Titles = {"", "ode"}
  Lamps = {TRUE, FALSE}
