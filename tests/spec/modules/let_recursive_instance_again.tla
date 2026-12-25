---- MODULE let_recursive_instance_again ----
\* The same, declared RECURSIVE first: an INSTANCE defines no operator so
\* declared, an error.
I == INSTANCE Spare
ASSUME LET RECURSIVE I
           I == INSTANCE Spare IN TRUE
====
