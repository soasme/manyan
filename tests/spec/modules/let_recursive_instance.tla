---- MODULE let_recursive_instance ----
\* An INSTANCE defines no operator a LET declares RECURSIVE: SANY rejects
\* it, with no outer definition of the name too.
ASSUME LET RECURSIVE Copy
           Copy == INSTANCE Spare IN TRUE
====
