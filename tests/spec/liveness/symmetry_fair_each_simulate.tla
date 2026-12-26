\* options: -strict -simulate num=50 -depth 40
\* -strict -simulate drops SYMMETRY for a temporal property, as -strict does:
\* a lasso closed up to symmetry need not be fair.
---- MODULE symmetry_fair_each_simulate ----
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
