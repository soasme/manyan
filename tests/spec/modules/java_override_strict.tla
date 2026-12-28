\* With -strict too, the TLA+ definitions beside a Java override are
\* checked: they are the module's meaning (#1550).
\* options: -strict
\* semantics: TLC loads Lights.class, here no class file, or what it defines
---- MODULE java_override_strict ----
EXTENDS Lights
VARIABLE x
Init == x = Switched
Next == UNCHANGED x
Lit == x = TRUE
====
INIT Init
NEXT Next
INVARIANT Lit
