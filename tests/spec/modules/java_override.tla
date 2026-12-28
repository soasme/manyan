\* A Java override beside a module, which TLC loads in place of its
\* definitions: Manyan cannot, and says so (#1550).
\* semantics: TLC loads Lights.class, here no class file, or what it defines
---- MODULE java_override ----
EXTENDS Lights
VARIABLE x
Init == x = Switched
Next == UNCHANGED x
Lit == x = TRUE
====
INIT Init
NEXT Next
INVARIANT Lit
