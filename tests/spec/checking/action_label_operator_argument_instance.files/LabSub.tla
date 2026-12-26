---- MODULE LabSub ----
VARIABLE lamp
Drive(Pick(_)) == lamp = "off" /\ lamp' = Pick("on")
====
