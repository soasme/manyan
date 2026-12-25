---- MODULE spec_by_let_operator ----
\* A SPECIFICATION through a LET's operator that applies its argument, as
\* TLC's test-model LetDef2Boxed. (soasme/manyan#382)
VARIABLE x
Init == x = TRUE
Next == x' = ~x
Same(def_arg) == def_arg
Lift == LET id(a(_)) == a(Init /\ [][Next]_x)
        IN id(Same)
====
SPECIFICATION Lift
