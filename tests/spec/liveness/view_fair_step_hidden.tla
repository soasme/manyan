---- MODULE view_fair_step_hidden ----
\* One that stays within the negation, of a variable the VIEW hides, is a
\* fair step: the property is violated, as TLC.
EXTENDS Integers
VARIABLES lamp, dial
Off == lamp = 0 /\ dial = 0
Turn == lamp' = lamp /\ dial' = 1 - dial
Run == Off /\ [][Turn]_<<lamp, dial>> /\ WF_<<lamp, dial>>(Turn)
Lit == <>(lamp = 1)
Seen == <<lamp>>
====
SPECIFICATION Run
PROPERTY Lit
VIEW Seen
