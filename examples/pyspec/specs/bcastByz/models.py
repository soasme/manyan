"""The models of the Examples' .cfg files of the same names."""

model("bcastByzNoBcast", module="bcastByz", specification="SpecNoBcast",
      invariants=["TypeOK", "FCConstraints", "Unforg"], properties=["CorrLtl", "RelayLtl"],
      constants={"N": 10, "T": 3, "F": 2})

model("bcastByz", module="bcastByz", specification="Spec", invariants=["TypeOK", "FCConstraints"],
      properties=["CorrLtl", "RelayLtl", "UnforgLtl"], constants={"N": 4, "T": 1, "F": 1})
