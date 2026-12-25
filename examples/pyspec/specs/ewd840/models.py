"""The models of the Examples' .cfg files of the same names."""

model("SyncTerminationDetection", module="SyncTerminationDetection", specification="Spec",
      invariants=["TypeOK", "TDCorrect"], properties=["Quiescence", "Liveness"], constants={"N": 7})

model("EWD840", module="EWD840", specification="Spec", check_deadlock=False,
      invariants=["TypeOK", "TerminationDetection", "Inv"], properties=["Liveness", "TDSpec"],
      constants={"N": 3})
