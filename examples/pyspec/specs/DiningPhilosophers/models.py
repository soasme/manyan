"""The models of the Examples' .cfg files of the same names."""

model("DiningPhilosophers", module="DiningPhilosophers", specification="Spec",
      invariants=["TypeOK", "NoDeadlock"], properties=["NoLivelock", "NoStarvation"], constants={"N": 5})
