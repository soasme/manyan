"""The models of the Examples' .cfg files of the same names."""

model("ElevatorSafetySmall", module="Elevator", specification="Spec",
      invariants=["TypeInvariant", "SafetyInvariant"],
      constants={"Person": {ModelValue("p1"), ModelValue("p2")}, "Elevator": {ModelValue("e1"), ModelValue("e2")}, "FloorCount": 2})

model("ElevatorLivenessMedium", module="Elevator", specification="Spec",
      invariants=["TypeInvariant", "SafetyInvariant"], properties=["TemporalInvariant"],
      constants={"Person": {ModelValue("p1"), ModelValue("p2")}, "Elevator": {ModelValue("e1"), ModelValue("e2")}, "FloorCount": 2})
