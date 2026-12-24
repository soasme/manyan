"""The models of the Examples' .cfg files of the same names."""

model("Simple", module="Simple", specification="Spec", invariants=["PCorrect", "TypeOK", "Inv"],
      constants={"N": 5})

model("SimpleRegular", module="SimpleRegular", specification="Spec", invariants=["PCorrect", "TypeOK", "Inv"],
      constants={"N": 8})
