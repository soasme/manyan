---- MODULE typed_model_values_initial_set ----
\* A set of model values of two types in an initial state: TLC builds it,
\* and fails where it first sorts it, printing the state (#1415).
EXTENDS TLCExt
VARIABLE owners
Init == owners = <<{TLCModelValue("P_one"), TLCModelValue("Q_two")}>>
Next == UNCHANGED owners
====
INIT Init
NEXT Next
