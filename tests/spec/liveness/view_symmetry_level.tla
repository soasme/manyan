---- MODULE view_symmetry_level ----
\* TLC evaluates the VIEW of a state a permutation changes on a new state, of
\* level 1: (b, r2) has the view of the initial state, a fair step to itself (#840).
EXTENDS Naturals, TLC
CONSTANTS r1, r2
VARIABLES hops, holder
Boot == hops = "a" /\ holder \in {r1, r2}
Sit == hops \in {"a", "b"} /\ hops' = (IF hops = "a" THEN "b" ELSE "c") /\ holder' \in {r1, r2}
Run == Boot /\ [][Sit]_<<hops, holder>> /\ WF_<<hops, holder>>(Sit)
Fills == <>(hops = "c")
Face == <<TLCGet("level"), holder>>
Perm == Permutations({r1, r2})
====
SPECIFICATION Run
PROPERTY Fills
VIEW Face
SYMMETRY Perm
CONSTANTS r1 = r1 r2 = r2
CHECK_DEADLOCK FALSE
