---- MODULE Fair ----
EXTENDS Naturals
VARIABLES light, done
vars == <<light, done>>
Init == light = 0 /\ done = FALSE
Blink == light' = 1 - light /\ UNCHANGED done
Go == light = 1 /\ ~done /\ done' = TRUE /\ UNCHANGED light
Next == Blink \/ Go
Weak == Init /\ [][Next]_vars /\ WF_vars(Blink) /\ WF_vars(Go)
Strong == Init /\ [][Next]_vars /\ WF_vars(Blink) /\ SF_vars(Go)
Done == <>(done = TRUE)
GreenLeads == (light = 1) ~> (done = TRUE)
Blinks == []<><<Blink>>_vars /\ [][done => done']_done
GoWhenGreen == [](light = 1 /\ ~done => ENABLED Go)
====
