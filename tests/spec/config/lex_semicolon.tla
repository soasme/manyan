---- MODULE lex_semicolon ----
\* A character TLC's lexer takes no token from is its lexical error, not a
\* parse error. (#864)
VARIABLE v
Start == v = 0
Step == UNCHANGED v
====
INIT Start
NEXT Step
;
