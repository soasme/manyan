\* SANY: test/tla2sany/corpus/use_or_hide.txt, "Complicated Use & Hide"

---- MODULE complicated_use_hide ----
USE x, 1 + 3
HIDE DEFS -., *, ^+
USE x DEF z, x
====

