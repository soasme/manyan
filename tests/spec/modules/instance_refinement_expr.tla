---- MODULE instance_refinement_expr ----
\* A refinement mapping of expressions (SelectSeq, a range): the action
\* property checked on each step with them, primed and unchanged, through
\* the instance; an action of UNCHANGED <<>>.
EXTENDS Naturals, Sequences
VARIABLE box, n
Init == box = <<>> /\ n = 0
Add == n < 3 /\ box' = Append(box, IF n % 2 = 0 THEN "pl" ELSE "tok") /\ n' = n + 1 /\ UNCHANGED <<>>
Drop == Len(box) > 0 /\ box' = Tail(box) /\ UNCHANGED n
Next == Add \/ Drop
pl == Len(SelectSeq(box, LAMBDA m: m = "pl"))
C == INSTANCE Counter WITH count <- pl, total <- n
Inv == \A i \in 1..Len(box) : box[i] \in {"pl", "tok"}
Refines == C!Spec
====
INIT Init
NEXT Next
INVARIANT Inv
PROPERTY Refines
