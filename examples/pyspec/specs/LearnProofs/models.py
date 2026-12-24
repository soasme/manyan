"""The models of the Examples' .cfg files of the same names."""

model("MCFindHighest", module="MCFindHighest", specification="Spec",
      invariants=["TypeOK", "InductiveInvariant", "DoneIndexValue", "Correctness"],
      constraints=["MCConstraint"], constants={"MaxLength": 3, "MaxNat": 4},
      replace={"Nat": "MCNat", "Seq": "MCSeq"})
