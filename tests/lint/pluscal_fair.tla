---- MODULE pluscal_fair ----
EXTENDS Naturals
(* --fair algorithm Count
variables x = 0;
begin
  Inc: while x < 3 do
    x := x + 1;
  end while;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "7c28162a" /\ chksum(tla) = "0")
VARIABLES x, pc
vars == << x, pc >>
Init == x = 0 /\ pc = "Inc"
Next == pc = "Inc" /\ x < 3 /\ x' = x + 1 /\ pc' = "Inc"
\* END TRANSLATION
====
