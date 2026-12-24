"""The models of the Examples' .cfg files of the same names."""

model("MCChangRoberts", module="MCChangRoberts", specification="Spec",
      invariants=["TypeOK", "Correctness"], properties=["Liveness"], check_deadlock=False,
      constants={"N": 3})
