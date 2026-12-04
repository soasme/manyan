\* SANY: test/tla2sany/corpus/except.txt, "Multiple nested record updates"

---- MODULE multiple_nested_record_updates ----
r == [a EXCEPT ![2]["a"][3] = @, !["b"][x] = 5, ![y][z] = "c"]
====

