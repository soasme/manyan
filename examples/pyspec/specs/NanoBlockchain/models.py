"""The models of the Examples' .cfg files of the same names."""

model("MCNanoSmall", module="MCNano", specification="Spec", view="View",
      constants={"Hash": {ModelValue("h1"), ModelValue("h2"), ModelValue("h3")}, "NoHashVal": ModelValue("NoHashVal"),
                 "PrivateKey": {ModelValue("prv1"), ModelValue("prv2")},
                 "PublicKey": {ModelValue("pub1"), ModelValue("pub2")},
                 "Node": {ModelValue("n1"), ModelValue("n2")}, "GenesisBalance": 3,
                 "NoBlockVal": ModelValue("NoBlockVal")},
      replace={"CalculateHash": "CalculateHashImpl"}, invariants=["TypeInvariant", "SafetyInvariant"])

model("MCNanoMedium", module="MCNano", specification="Spec", view="View",
      constants={"Hash": {ModelValue("h1"), ModelValue("h2"), ModelValue("h3"), ModelValue("h4")}, "NoHashVal": ModelValue("NoHashVal"),
                 "PrivateKey": {ModelValue("prv1"), ModelValue("prv2")},
                 "PublicKey": {ModelValue("pub1"), ModelValue("pub2")},
                 "Node": {ModelValue("n1"), ModelValue("n2")}, "GenesisBalance": 3,
                 "NoBlockVal": ModelValue("NoBlockVal")},
      replace={"CalculateHash": "CalculateHashImpl"}, invariants=["TypeInvariant", "SafetyInvariant"])
