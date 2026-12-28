---- MODULE inv_option_constant ----
\* (#1276) An -inv that is constant is checked as any other, where a constant
\* invariant of the configuration is refused or warned about.
\* options: -inv T -inv F -continue -deadlock
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
T == TRUE
F == FALSE
====
INIT Init
NEXT Next
