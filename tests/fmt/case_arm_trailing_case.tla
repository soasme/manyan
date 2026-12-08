---- MODULE case_arm_trailing_case ----
\* (apalache-printer-009) An arm of CASE, not the last, whose value ends in a
\* CASE (under CHOOSE, \E, LET or ELSE) keeps its parentheses: without them
\* the inner CASE takes the outer one's later arms.
EXTENDS Integers
Choose == CASE TRUE -> (CHOOSE c \in {TRUE} : (CASE TRUE -> TRUE)) [] FALSE -> (lab :: TRUE)
Exists == CASE FALSE -> (\E c \in {1} : (CASE c = 2 -> TRUE)) [] OTHER -> TRUE
Let == CASE FALSE -> (LET c == 1 IN (CASE TRUE -> c)) [] OTHER -> 2
Else == CASE FALSE -> (IF TRUE THEN 1 ELSE (CASE TRUE -> 3)) [] OTHER -> 2
Direct == CASE TRUE -> (CASE FALSE -> 1 [] OTHER -> 2) [] OTHER -> 3
Last == CASE FALSE -> 1 [] OTHER -> (CASE FALSE -> 2 [] OTHER -> 3)
====
