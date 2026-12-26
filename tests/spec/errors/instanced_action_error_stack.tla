---- MODULE instanced_action_error_stack ----
\* An error in an action an instance substitutes in: TLC's stack starts at
\* the INSTANCE statement, not at the action's use. (#861)
EXTENDS Integers
VARIABLE dial
Sub == INSTANCE Gear WITH wheel <- dial + 100
Plain == INSTANCE Gear2
Init == dial = 2
Next == \/ UNCHANGED dial
        \/ Sub!Turn
====
INIT Init
NEXT Next
