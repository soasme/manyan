\* SANY: test/tla2sany/corpus/except.txt, "Single nested record update"

---- MODULE single_nested_record_update ----
r == [a EXCEPT ![2]["a"][3] = @ + 1]
====

