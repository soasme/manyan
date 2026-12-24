"""The models of the Examples' .cfg files of the same names."""

model("DieHard", module="DieHard", specification="Spec", invariants=["TypeOK", "NotSolved"])
model("MCDieHarder", module="MCDieHarder", specification="Spec", invariants=["TypeOK", "NotSolved"],
      constants={"Goal": 4}, replace={"Jug": "MCJug", "Capacity": "MCCapacity"})
