"""The models of the Examples' .cfg files of the same names."""

model("MC", module="MC", specification="Spec", invariants=["Invariants"],
      properties=["CarsInBridgeExitBridge", "CarsEnterBridge"],
      replace={"CarsRight": "const_1615720459299211000", "CarsLeft": "const_1615720459299212000",
               "Bridge": "const_1615720459299213000", "Positions": "const_1615720459299214000"})
