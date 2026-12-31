---- MODULE IO ----
EXTENDS IOUtils, Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x
Inv == /\ Serialize("a", "/tmp/tlasm-e2e-io.out", [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"WRITE", "CREATE">>]).exitValue = 0
       /\ IOEnv.HOME = IOEnv.HOME
====
