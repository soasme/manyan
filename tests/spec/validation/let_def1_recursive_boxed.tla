---- MODULE let_def1_recursive_boxed ----
\* ValidationTestSuite: LetDef1Recursive with Boxed, CHECK_DEADLOCK TRUE; the model TLC checks.
\* semantics: x1(FALSE) is x1(TRUE), [][x']_x0, an action property violated
\* on the first step, as Apalache finds; TLC rejects it (tlaplus/tlaplus#1389).
\* options: -lncheck final -messagesAsErrors 4800,4801,1000,2142,2141,2139,2140,2400,2402,2403,2143,2144,2156
VARIABLE
    x,
    y
vars == <<x, y>>
x0 == <<x>>
Init == (x = TRUE) /\ (y = TRUE)
Next == (x' = ~x) /\ (y' = x)
Spec == Init /\ [][Next]_vars
Inv == x => y
Prop == 
    LET
        RECURSIVE x1(_)
        x1(x2) == 
            IF x2
            THEN [][x']_x0
            ELSE x1(~x2)
    IN x1(FALSE)
====
SPECIFICATION
    Spec

CHECK_DEADLOCK
    TRUE

INVARIANT
    Inv

PROPERTY
    Prop
