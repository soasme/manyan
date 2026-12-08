---- MODULE assume_not_boolean ----
\* (tlc-004) An assumption whose value is not a Boolean fails to evaluate;
\* it is not false.
ASSUME [t \in {"T"} |-> <<>>]["T"]
====
