"""The models of the Examples' .cfg files of the same names."""

model("Huang", module="Huang", specification="Spec", invariants=["TypeOK"], properties=["Safe", "Live"],
      constraints=["StateConstraint"], alias="Alias", check_deadlock=False,
      constants={"L": ModelValue("L"), "P1": ModelValue("P1"), "P2": ModelValue("P2"), "P3": ModelValue("P3"),
                 "P4": ModelValue("P4"), "Leader": ModelValue("L"),
                 "Procs": {ModelValue("P1"), ModelValue("P2"), ModelValue("P3"), ModelValue("P4"), ModelValue("L")}})
