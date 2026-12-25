---- MODULE unchanged_instance_then_error ----
\* After UNCHANGED of an instance's operator, TLC keeps its position, not the INSTANCE's.
EXTENDS Naturals
VARIABLES bass, treble
INSTANCE Mixer WITH left <- bass, right <- treble
Start == bass = 1 /\ treble = 0
Step == UNCHANGED one /\ 1 + {1} = 0
====
INIT Start
NEXT Step
