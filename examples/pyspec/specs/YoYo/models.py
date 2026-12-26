"""The models of the Examples' .cfg files of the same names."""

model("MCYoYoPruning", module="MCYoYoPruning", specification="Spec",
      invariants=["TypeOK", "NeighborInv", "FinishIffTerminated"], properties=["Liveness"], check_deadlock=False)

model("MCYoYoNoPruning", module="MCYoYoNoPruning", specification="Spec", invariants=["TypeOK", "NeighborInv"],
      properties=["NoNewSource", "Liveness"])

model("YoYoAllGraphs", module="YoYoAllGraphs", specification="Spec", constants={"N": 5},
      invariants=["TypeOK", "NeighborInv", "FinishIffTerminated"], properties=["Liveness"], check_deadlock=False)
