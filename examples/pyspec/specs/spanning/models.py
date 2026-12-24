"""The models of the Examples' .cfg files of the same names."""

model("MC_spanning", module="MC_spanning", specification="Spec", invariants=["TypeOK", "SntMsg"],
      constants={"Proc": {1, 2, 3}, "NoPrnt": ModelValue("NoPrnt"), "root": 1},
      replace={"nbrs": "Neighbors"})
