---- MODULE pluscal_missing_semicolon ----
\* As SANY: the translator's error for a `;' left out before a statement,
\* then the algorithm changed.
EXTENDS Naturals, TLC
(*
--algorithm A
variables x = 0;
begin
l: x := 1
print x;
end algorithm
*)
\* BEGIN TRANSLATION (chksum(pcal) = "0" /\ chksum(tla) = "0")
\* END TRANSLATION
====
