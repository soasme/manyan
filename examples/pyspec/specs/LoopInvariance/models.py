"""The models of the Examples' .cfg files of the same names."""

model("MCBinarySearch", module="MCBinarySearch", specification="Spec",
      invariants=["resultCorrect", "TypeOK", "Inv"], properties=["Termination"],
      constants={"Values": {1, 2, 3, 4, 5}, "MaxSeqLen": 8}, replace={"Seq": "LimitedSeq"})
