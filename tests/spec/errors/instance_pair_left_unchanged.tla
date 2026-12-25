---- MODULE instance_pair_left_unchanged ----
\* UNCHANGED of an instance's tuple that fails: the call's positions once, as TLC lists them.
VARIABLES bass, treble
INSTANCE Mixer WITH left <- bass, right <- treble
Start == bass \in {1, 2} /\ treble = 0
Step == UNCHANGED channels
====
INIT Start
NEXT Step
