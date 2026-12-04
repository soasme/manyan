\* SANY: test/tla2sany/corpus/step_expressions.txt, "Various Valid Step Expressions"

---- MODULE various_valid_step_expressions ----
Prop == [][x = {1, 2}]_x
Prop == [][1 \in {1, 2}]_x
Prop == [][LET S == {1, 2} IN x \in S]_x
Prop == [][LET S == {1, 2} IN x \in {1, 2}]_x
Prop == [][TRUE /\ x \in {1, 2}]_x
====

