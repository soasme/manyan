\* SANY: test/tla2sany/corpus/except.txt, "Multiple nested record updates with mixed dot/function syntax"

---- MODULE multiple_nested_record_updates_with_mixed_dot_function_syntax ----
r == [a EXCEPT !.a.b["c"] = "b", ![2].x = @]
====

