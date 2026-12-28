---- MODULE assume_extends_order ----
\* The assumptions of extended modules, at any depth, in the order of
\* EXTENDS, a module met twice checked twice; an instance brings none (#1295).
EXTENDS C, X
INSTANCE I
ASSUME PrintT("root")
====
