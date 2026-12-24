"""The twins' models: each is the .cfg of the same name."""

model("Values", module="Values", init="Init", next="Next", constants={"NoVal": ModelValue("NoVal")})
model("Modules", module="Modules", init="Init", next="Next", invariants=["Inv"], check_deadlock=False)
model("FairWeak", module="Fair", specification="Weak", properties=["Blinks", "GoWhenGreen", "Done", "GreenLeads"])
model("FairStrong", module="Fair", specification="Strong", properties=["Blinks", "GoWhenGreen", "Done", "GreenLeads"])
model("Symmetry", module="Symmetry", init="Init", next="Next", symmetry="Alike", constraints=["Few"],
      action_constraints=["OneAtATime"], invariants=["NotAll"], alias="Shown",
      constants={"Worker": {ModelValue("w1"), ModelValue("w2"), ModelValue("w3")}})
model("View", module="Symmetry", init="Init", next="Next", view="Seen", constraints=["Few"],
      constants={"Worker": {ModelValue("w1"), ModelValue("w2"), ModelValue("w3")}})
