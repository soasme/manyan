\* A function @@ made is printed as written until TLC sorts it, as to compare
\* it: by ToString, and by an error that applies it (#1516).
---- MODULE atat_written_order ----
EXTENDS TLC
f == LET r == "z" :> 2 @@ "a" :> 3 IN PrintT(ToString(r)) /\ r = r /\ PrintT(ToString(r))
ASSUME f
ASSUME PrintT([x |-> "z" :> 2 @@ "a" :> 3].x.b)
====
