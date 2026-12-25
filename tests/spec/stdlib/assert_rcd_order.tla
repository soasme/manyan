---- MODULE assert_rcd_order ----
\* Assert shows a record's fields in the order the spec writes them, not
\* the order TLC first saw the names (upstream NormalizationAssume's
\* AssertRcdOrder).
EXTENDS TLC
Rcd == [fld2 |-> 0]
ASSUME Assert(FALSE, [fld1 |-> 1, fld2 |-> 2])
====
