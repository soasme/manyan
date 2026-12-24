"""The models of the Examples' .cfg files of the same names."""

model("MCParReach", module="MCParReach", specification="Spec", invariants=["Inv"], properties=["Refines"],
      constants={"Nodes": {ModelValue("n1"), ModelValue("n2"), ModelValue("n3"), ModelValue("n4")}, "Root": ModelValue("n1"), "Procs": {ModelValue("p1"), ModelValue("p2")}},
      replace={"Succ": "ConnectedToSomeButNotAll", "Seq": "LimitedSeq"})
