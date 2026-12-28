---- MODULE config_file_missing ----
\* A configuration file that does not exist.
\* options: -config Nothere.cfg
VARIABLE x
Init == x = 0
Next == x' = x
====
