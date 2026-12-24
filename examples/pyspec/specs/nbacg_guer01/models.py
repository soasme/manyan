"""The models of the Examples' .cfg files of the same names."""

model("nbacg_guer01", module="nbacg_guer01", specification="Spec", invariants=["TypeOK"],
      properties=["AgrrLtl", "AbortValidityLtl", "CommitValidityLtl", "TerminationLtl"], constants={"N": 3})
