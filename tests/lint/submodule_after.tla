---- MODULE submodule_after ----
---- MODULE Inner ----
EXTENDS Naturals
X == 1 + 1
====
---- MODULE Naturals ----
====
INSTANCE Inner
====
