---- MODULE stuttering_instance_spec ----
\* The stuttering warning places a Spec got through INSTANCE at the INSTANCE,
\* as TLC.
EXTENDS Naturals
VARIABLE x
INSTANCE stuttering_instance_spec_base
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
