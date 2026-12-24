"""The models of the Examples' .cfg files of the same names."""

model("MCRealTimeHourClock", module="MCRealTimeHourClock", init="BigInit", next="BigNext",
      properties=["ErrorTemporal"], constants={"Rho": 1, "MaxReal": 5, "SecondsPerHour": 2})
