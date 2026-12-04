\* SANY: test/tla2sany/corpus/except.txt, "Single nested record update with dot syntax"

---- MODULE single_nested_record_update_with_dot_syntax ----
r == [a EXCEPT !.x.y.z = "b"]
====

