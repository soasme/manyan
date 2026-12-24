"""The models of the Examples' .cfg files of the same names."""

model("MCMajority", module="MCMajority", specification="Spec", invariants=["TypeOK", "Correct", "Inv"],
      check_deadlock=False, replace={"Seq": "BoundedSeq"},
      constants={"A": ModelValue("A"), "B": ModelValue("B"), "C": ModelValue("C"), "bound": 5})
