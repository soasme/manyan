"""The models of the Examples' .cfg files of the same names."""

model("Prisoner", module="Prisoner", specification="Spec", properties=["Terminating"],
      invariants=["TypeOK", "VictoryOK"], constants={"Prisoner": {"Alice", "Bob", "Eve"}, "Light_Unknown": False})

model("PrisonerSolo", module="Prisoner", specification="Spec", properties=["Terminating"],
      invariants=["TypeOK", "VictoryOK"], constants={"Prisoner": {"Alice"}, "Light_Unknown": False})

model("PrisonerSoloLightUnknown", module="Prisoner", specification="Spec", properties=["Terminating"],
      invariants=["TypeOK", "VictoryOK"], constants={"Prisoner": {"Alice"}, "Light_Unknown": True})

model("PrisonerLightUnknown", module="Prisoner", specification="Spec", properties=["Terminating"],
      invariants=["TypeOK", "VictoryOK"], constants={"Prisoner": {"Alice", "Bob", "Eve"}, "Light_Unknown": True})
