---- MODULE missing_init_before_view ----
\* And before a VIEW is found constant (#1056).
VARIABLE x
V == TRUE
====
VIEW V
