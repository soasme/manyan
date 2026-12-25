---- MODULE let_instance_again ----
\* A LET's INSTANCE under the name of the module's: SANY warns of the name
\* alone, none of the definitions it instantiates.
I == INSTANCE Spare
ASSUME LET I == INSTANCE Spare IN I!Half = 1
====
