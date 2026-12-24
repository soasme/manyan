"""The models of the Examples' .cfg files of the same names."""

model("Chameneos", module="Chameneos", specification="Spec", invariants=["TypeOK", "SumMet"], check_deadlock=False,
      constants={"N": 4, "M": 4, "Faded": ModelValue("Faded"), "MeetingPlaceEmpty": ModelValue("MeetingPlaceEmpty")})
