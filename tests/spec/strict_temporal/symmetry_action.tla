\* options: -strict
\* semantics: who may stay p1 for ever, with no step that changes it
\* A temporal property is checked without the SYMMETRY, so its action is
\* checked as any other.
---- MODULE symmetry_action ----
EXTENDS TLC
CONSTANT P
VARIABLE who
Init == who \in P
Next == who' \in P
Spec == Init /\ [][Next]_who
Ev == <><<who' # who>>_who
Sym == Permutations(P)
====
SPECIFICATION Spec
CONSTANT P = {p1, p2}
SYMMETRY Sym
PROPERTY Ev
CHECK_DEADLOCK FALSE
