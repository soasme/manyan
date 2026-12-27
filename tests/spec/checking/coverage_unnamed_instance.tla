\* options: -coverage 60
\* A specification that comes through an unnamed INSTANCE: the next-state
\* relation's action is headed by the whole INSTANCE statement.
---- MODULE coverage_unnamed_instance ----
EXTENDS Naturals
VARIABLE level
INSTANCE Meter
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
