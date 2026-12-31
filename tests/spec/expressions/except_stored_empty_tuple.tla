---- MODULE except_stored_empty_tuple ----
\* <<>> kept in a state is a tuple still: an EXCEPT on a string key fails as
\* in TLC, without -strict (except_empty_tuple). An empty function only warns
\* (except_empty_function). (#1874)
VARIABLE x
Init == x = <<>>
Next == x' = [x EXCEPT !["a"] = 2]
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
