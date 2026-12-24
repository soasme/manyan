"""The models of the Examples' .cfg files of the same names."""

model("SyncTerminationDetection", module="SyncTerminationDetection", specification="Spec",
      invariants=["TypeOK", "TDCorrect"], properties=["Quiescence", "Liveness"], constants={"N": 7})
