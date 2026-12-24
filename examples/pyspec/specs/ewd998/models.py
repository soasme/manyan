"""The models of the Examples' .cfg files of the same names."""

model("AsyncTerminationDetection", module="AsyncTerminationDetection", specification="Spec",
      invariants=["TypeOK", "Safe"], properties=["Quiescence", "Live"], constraints=["StateConstraint"],
      constants={"N": 4})
