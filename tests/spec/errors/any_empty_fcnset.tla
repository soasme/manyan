---- MODULE any_empty_fcnset ----
\* TLC refuses to say whether Any is empty, so it refuses [Any -> {}]
\* against [{"ref"} -> {}] (upstream EmptySetEqAssume): TLA+ defines Any as
\* CHOOSE x : TRUE, and [Any -> {}] is {} or { <<>> } as Any is not empty or is.
EXTENDS TLC
ASSUME PrintT([{"ref"} -> {}] = [Any -> {}])
====
