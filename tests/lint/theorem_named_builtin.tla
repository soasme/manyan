---- MODULE theorem_named_builtin ----
\* SANY reads TRUE, FALSE, BOOLEAN and STRING as names: a theorem or an
\* assumption named so is a built-in redefined, and the module goes on.
\* (make fuzz-lint-oracle seed 1213, from assume_prove_new_part.)
THEOREM TRUE == ASSUME NEW c \in {} PROVE TRUE
THEOREM TRUE BY T!1
LEMMA BOOLEAN == TRUE
ASSUME STRING == TRUE
P == T!1!1
Q == TRUE!1
====
