---- MODULE Modules ----
EXTENDS Shared
VARIABLES left, right, raised
Left == INSTANCE Cell WITH cell <- left, Limit <- 2
Right == INSTANCE Cell WITH cell <- right, Limit <- Max - 2
Either(c, n) == INSTANCE Cell WITH cell <- c, Limit <- n
INSTANCE Flag WITH up <- raised
Init == steps = 0 /\ Left!Init /\ Right!Init /\ raised = FALSE
Next == \/ Tick /\ ((Left!Up /\ UNCHANGED right) \/ ((Right!Up \/ Right!Down(2)) /\ UNCHANGED left)) /\ UNCHANGED raised
        \/ Either(left, 1)!Down(1) /\ UNCHANGED <<steps, right, raised>>
        \/ Raise /\ UNCHANGED <<steps, left, right>>
Inv == Left!AtMost /\ Right!AtMost /\ Either(right, Max)!AtMost /\ right <= 3
====
