"""The models of the Examples' .cfg files of the same names."""

model("MissionariesAndCannibals", module="MissionariesAndCannibals", init="Init", next="Next",
      invariants=["TypeOK", "Solution"],
      constants={"Missionaries": {ModelValue("m1"), ModelValue("m2"), ModelValue("m3")}, "Cannibals": {ModelValue("c1"), ModelValue("c2"), ModelValue("c3")}})
