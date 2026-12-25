"""The models of the Examples' .cfg files of the same names."""

model("MCEWD687a", module="MCEWD687a", specification="Spec",
      invariants=["TypeOK", "CountersConsistent", "TreeWithRoot", "DT1Inv"], properties=["DT2"],
      constraints=["StateConstraint"], check_deadlock=False,
      constants={"Leader": ModelValue("Leader"), "P1": ModelValue("P1"), "P2": ModelValue("P2"),
                 "P3": ModelValue("P3"), "MaxCounter": 3},
      replace={"Procs": "MCProcs", "Edges": "MCEdges"})
