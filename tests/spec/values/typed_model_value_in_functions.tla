---- MODULE typed_model_value_in_functions ----
\* A typed model value asked of a set of functions is an error naming its type.
EXTENDS TLC
CONSTANT C_one
ASSUME PrintT(C_one \in [{1} -> {1}])
====
CONSTANT C_one = C_one
