\* SANY: test/tla2sany/corpus/except.txt, "Multiple nested record updates with dot syntax"

---- MODULE multiple_nested_record_updates_with_dot_syntax ----
r == [a EXCEPT !.a.b.c = @, !.b.x = 5]
====

