---- MODULE view_fair_step_second_tlc ----
\* options: -fp 0
\* TLC's answer here depends on its fingerprint polynomial: a few report it.
\* Two steps lead back to the view: one changes nothing, the next turns the
\* dial. TLC reads the fairness from the first, and misses the second.
EXTENDS Integers
VARIABLES lamp, dial
Off == lamp = 0 /\ dial = 0
Turn == lamp' = lamp /\ dial' \in {0, 1}
Run == Off /\ [][Turn]_<<lamp, dial>> /\ WF_<<lamp, dial>>(Turn)
Lit == <>(lamp = 1)
Seen == <<lamp>>
====
SPECIFICATION Run
PROPERTY Lit
VIEW Seen
