---- MODULE lex_byte_order_mark ----
\* A byte order mark is no token of TLC's lexer. (#864)
VARIABLE v
Start == v = 0
Step == UNCHANGED v
====
﻿INIT Start
NEXT Step
