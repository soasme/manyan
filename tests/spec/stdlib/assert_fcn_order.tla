---- MODULE assert_fcn_order ----
\* Assert shows the domain of a function that @@ builds in the order the
\* spec writes it (upstream NormalizationAssume's AssertFcnOrder).
EXTENDS TLC
Rcd == [fld2 |-> 0]
ASSUME Assert(FALSE, ("fld1" :> 0) @@ ("fld2" :> 0))
====
