\* SANY: test/tla2sany/corpus/use_or_hide.txt, "Use & Hide Modules"

---- MODULE use_hide_modules ----
USE x, MODULE M, 1 + 3
HIDE DEFS MODULE M, -., *, ^+
USE x, MODULE M DEF MODULE M, x
====

