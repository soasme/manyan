"""The models of the Examples' .cfg files of the same names."""

model("MCEcho", module="MCEcho", specification="TestSpec", invariants=["TypeOK", "AncestorProperties"],
      constants={"NoNode": ModelValue("NoNode")}, replace={"Node": "N1", "initiator": "I1", "R": "R1"})
