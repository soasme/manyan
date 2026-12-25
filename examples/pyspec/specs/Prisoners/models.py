"""The models of the Examples' .cfg files of the same names."""

model("Prisoners", module="Prisoners", specification="Spec", invariants=["TypeOK", "CountInvariant"],
      properties=["Safety", "Liveness"], constants={"Prisoner": {ModelValue("p1"), ModelValue("p2"), ModelValue("p3"), ModelValue("p4")}, "Counter": ModelValue("p1")})
