---- MODULE symmetry_fair_each ----
\* options: -strict
\* semantics: each switch that stays off is turned on, by its own fairness, so both are on at some time
\* TLC keeps one state of each orbit and reads the fairness there: it takes
\* turning one switch on and off for ever to be fair to both.
EXTENDS TLC
CONSTANT Switch
VARIABLE lit
On(s) == ~lit[s] /\ lit' = [lit EXCEPT ![s] = TRUE]
Out(s) == lit[s] /\ lit' = [lit EXCEPT ![s] = FALSE]
Dark == lit = [s \in Switch |-> FALSE]
Flick == \E s \in Switch : On(s) \/ Out(s)
Run == Dark /\ [][Flick]_lit /\ \A s \in Switch : WF_lit(On(s))
EachLit == \A s \in Switch : <>lit[s]
Alike == Permutations(Switch)
====
CONSTANT Switch = {s1, s2}
SPECIFICATION Run
PROPERTY EachLit
SYMMETRY Alike
