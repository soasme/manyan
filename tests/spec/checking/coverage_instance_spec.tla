\* options: -coverage 60
\* -coverage of an instance's specification: as TLC, its initial predicate
\* is <Init ...> with the INSTANCE statement as its location, not the name
\* of the specification.
---- MODULE coverage_instance_spec ----
EXTENDS Naturals
VARIABLE n
I == INSTANCE CoverageHeaders
Spec == I!Spec
====
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
