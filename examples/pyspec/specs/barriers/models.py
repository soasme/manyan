"""The models of the Examples' .cfg files of the same names."""

model("Barrier", module="Barrier", specification="Spec", invariants=["TypeOK"], properties=["BarrierProperty"],
      constants={"N": 6})
