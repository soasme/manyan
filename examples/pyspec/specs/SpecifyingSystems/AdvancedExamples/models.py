"""The models of the Examples' .cfg files of the same names."""

model("MCInnerSequential", module="MCInnerSequential", specification="Spec", invariants=["DataInvariant"],
      properties=["AlwaysResponds"], constraints=["Constraint"],
      constants={"Reg": {ModelValue("r1")}, "Adr": {ModelValue("a1")}, "Val": {ModelValue("v1"), ModelValue("v2")}, "Proc": {ModelValue("p1"), ModelValue("p2")},
                 "Done": ModelValue("Done"), "MaxQLen": 2})
