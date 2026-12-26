---- MODULE mixed_kind_sets_unsorted ----
\* Asking whether a product or record set is finite sorts none of its parts,
\* so parts of mixed kinds pass. (#832)
EXTENDS Integers, FiniteSets, TLC
VARIABLE lamp
Boot == lamp = 4
Hold == UNCHANGED lamp
Ok == LET kinds == {lamp, FALSE}
      IN IsFiniteSet({"p"} \X kinds) /\ IsFiniteSet([k : kinds])
====
INIT Boot
NEXT Hold
INVARIANT Ok
CHECK_DEADLOCK FALSE
