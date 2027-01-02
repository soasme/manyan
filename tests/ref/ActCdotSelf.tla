---- MODULE ActCdotSelf ----
\* A \cdot A of an action with itself: two flips of b in one step leave b as it was, so
\* the one state steps to itself and never deadlocks. TLC runs \cdot only with
\* -Dtlc2.tool.impl.Tool.cdot=true, and answers as here.
VARIABLE b
Flip == b' = ~b
Init == b = FALSE
Next == Flip \cdot Flip
Spec == Init /\ [][Next]_b
====
