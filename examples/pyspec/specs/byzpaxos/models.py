"""The models of the Examples' .cfg files of the same names."""

model("Consensus", module="Consensus", specification="LiveSpec", invariants=["TypeOK", "Inv"],
      properties=["Success"], check_deadlock=False, constants={"Value": {ModelValue("v1"), ModelValue("v2"), ModelValue("v3")}})
