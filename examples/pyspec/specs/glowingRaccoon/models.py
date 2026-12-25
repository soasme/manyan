"""The models of the Examples' .cfg files of the same names."""

model("clean", module="clean", specification="Spec", invariants=["TypeOK", "primerPositive", "preservationInvariant"],
      properties=["preservationProperty"], constants={"DNA": 5, "PRIMER": 5})

model("stages", module="stages", specification="Spec", invariants=["TypeOK"], properties=["cleanSpec", "primerDepleted"],
      check_deadlock=False, constants={"DNA": 5, "PRIMER": 5})

model("product", module="product", specification="Spec", invariants=["TypeOK", "thirdCycleProduct"],
      properties=["stagesSpec", "primerDepleted"], check_deadlock=False, constants={"DNA": 5, "PRIMER": 5})
