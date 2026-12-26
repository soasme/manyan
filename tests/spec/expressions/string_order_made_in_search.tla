---- MODULE string_order_made_in_search ----
\* A string the search makes orders by when it is made, "kb" before "ka",
\* though a constant expression later names them the other way. (#855)
EXTENDS Sequences
VARIABLES made, stage
Boot == made = "" /\ stage = "first"
Move == \/ stage = "first" /\ made' = "k" \o "b" /\ stage' = "second"
        \/ stage = "second" /\ made' = "k" \o "a" /\ stage' = "done"
Pick == stage # "done" \/ (CHOOSE s \in {"k" \o "a", "k" \o "b"} : TRUE) = "k" \o "b"
====
INIT Boot
NEXT Move
INVARIANT Pick
CHECK_DEADLOCK FALSE
