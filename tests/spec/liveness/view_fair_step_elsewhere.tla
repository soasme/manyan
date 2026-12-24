---- MODULE view_fair_step_elsewhere ----
\* A step the VIEW hides is no fair step of a behavior that stays put when
\* the state it leads to breaks the property's negation: no violation, as TLC.
EXTENDS Integers
VARIABLE lamp
Off == lamp = 0
Flip == lamp' = 1 - lamp
Run == Off /\ [][Flip]_lamp /\ WF_lamp(Flip)
Lit == <>(lamp = 1)
Same == lamp > 1
====
SPECIFICATION Run
PROPERTY Lit
VIEW Same
