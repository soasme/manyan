"""The models of the Examples' .cfg files of the same names."""

model("MCKVSSafetySmall", module="MCKVS", specification="Spec", invariants=["TypeInvariant", "TxLifecycle"],
      constants={"Key": {ModelValue("k1"), ModelValue("k2")}, "Val": {ModelValue("v1"), ModelValue("v2")}, "TxId": {ModelValue("t1"), ModelValue("t2"), ModelValue("t3")},
                 "NoVal": ModelValue("NoVal")})

model("MCKVsnap", module="MCKVsnap", specification="Spec", invariants=["TypeOK", "SnapshotIsolation"],
      properties=["Termination"], symmetry="TxIdSymmetric",
      constants={"Key": {ModelValue("k1"), ModelValue("k2")}, "TxId": {ModelValue("t1"), ModelValue("t2"), ModelValue("t3")},
                 "NoVal": ModelValue("NoVal")})
