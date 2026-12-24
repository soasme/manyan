"""The models of the Examples' .cfg files of the same names."""

model("MCQuicksort", module="MCQuicksort", specification="Spec", invariants=["PCorrect", "TypeOK", "Inv"],
      properties=["Termination"], constants={"Values": {1, 2, 3}, "MaxSeqLen": 4}, replace={"Seq": "LimitedSeq"})
