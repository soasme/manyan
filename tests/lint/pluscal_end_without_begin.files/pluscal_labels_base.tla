---- MODULE pluscal_labels_base ----
EXTENDS Naturals
(* --algorithm Base
variables y = 0;
procedure P(a) begin
  P1: y := a; return;
end procedure;
process Q \in 1..2
variables a = 0;
begin
  Q1: call P(1);
  Q2: a := y;
end process;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "0" /\ chksum(tla) \in STRING)
\* END TRANSLATION
====
