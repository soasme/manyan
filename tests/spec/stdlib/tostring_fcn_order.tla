---- MODULE tostring_fcn_order ----
\* ToString shows the domain of a function that @@ builds in the order the
\* spec writes it, not in the order TLC first saw the names: [fld2 |-> 0]
\* comes first here, and "b" and "a" are names of the standard modules
\* (upstream NormalizationAssume's ToStringFcnOrder).
EXTENDS Naturals, TLC
ASSUME PrintT(ToString([fld2 |-> 0]))
ASSUME PrintT(ToString(("fld1" :> 0) @@ ("fld2" :> 0)))
ASSUME PrintT(ToString(("b" :> 0) @@ ("a" :> 0)))
ASSUME PrintT(ToString([("fld2" :> 0) @@ ("fld1" :> 0) EXCEPT !["fld1"] = 1]))
ASSUME PrintT(("fld1" :> 0) @@ ("fld2" :> 0))
====
