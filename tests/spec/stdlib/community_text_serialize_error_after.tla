---- MODULE community_text_serialize_error_after ----
\* An error after a Serialize that caught one: its trace is its own, not the
\* caught argument's. (#168)
\* options: -allow-io
\* semantics: TLC's trace also keeps the positions its method left on the stack
\* as it caught the argument's error.
EXTENDS TLC, IOUtils, Naturals
O == [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"WRITE", "CREATE">>]
VARIABLE x
Init == x = 0
Next == /\ PrintT(Serialize(ToString(1 \div x), "o.data", O).exitValue)
        /\ x' = 1 % x
====
INIT Init
NEXT Next
