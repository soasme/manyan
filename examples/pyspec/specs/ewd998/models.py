"""The models of the Examples' .cfg files of the same names."""

model("AsyncTerminationDetection", module="AsyncTerminationDetection", specification="Spec",
      invariants=["TypeOK", "Safe"], properties=["Quiescence", "Live"], constraints=["StateConstraint"],
      constants={"N": 4})

model("EWD998PCal", module="EWD998PCal", specification="Spec", properties=["EWD998Spec"],
      constraints=["StateConstraint"], alias="Alias", constants={"N": 3})

model("EWD998ChanID", module="EWD998ChanID", specification="Spec", invariants=["EWD998Safe", "Max3TokenRounds"],
      properties=["EWD998ChanSpec", "EWD998Live"], constraints=["EWD998ChanStateConstraint"], view="View",
      check_deadlock=False,
      constants={"Node": {ModelValue("n1"), ModelValue("n2"), ModelValue("n3"), ModelValue("n4"), ModelValue("n5")}})
