"""The models of the Examples' .cfg files of the same names."""

model("MCInnerFIFO", module="MCInnerFIFO", specification="Spec", invariants=["TypeInvariant"],
      constraints=["qConstraint"], constants={"Message": {ModelValue("m1"), ModelValue("m2"), ModelValue("m3")}, "qLen": 3})
