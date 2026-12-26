---- MODULE lex_question_tab ----
\* ? begins only ??: TLC names the character after it, at its column, a
\* tab to the next eighth. (#864)
VARIABLE v
Start == v = 0
Step == UNCHANGED v
====
INIT Start
NEXT Step
?	
