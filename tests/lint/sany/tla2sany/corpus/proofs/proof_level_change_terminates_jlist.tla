\* SANY: test/tla2sany/corpus/proofs.txt, "Proof Level Change Terminates Jlist"

---- MODULE proof_level_change_terminates_jlist ----
THEOREM TRUE
<*> /\ 1
    /\ 2
      <+> QED BY
        \/ 1
        \/ 2
          <*> QED
====

