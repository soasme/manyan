---- MODULE pluscal_assign_undeclared_macro ----
\* As pcal's translator: an assignment a macro makes to what is no
\* variable is located in the macro, and at the call.
(* --algorithm A {
variables x = 0;
macro M(v) { v := 1 }
{ M(x); M(z) } }
*)
\* BEGIN TRANSLATION (chksum(pcal) = "0" /\ chksum(tla) = "0")
\* END TRANSLATION
====
