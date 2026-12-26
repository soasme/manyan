"""The models of the Examples' .cfg files of the same names."""

model("DiningPhilosophers", module="DiningPhilosophers", specification="Spec",
      invariants=["TypeOK", "NoDeadlock"], properties=["NoLivelock", "NoStarvation"], constants={"N": 5})

model("DiningPhilosophersPCal", module="DiningPhilosophersPCal", specification="Spec",
      invariants=["TypeOK", "ExclusiveAccess"], properties=["NobodyStarves"], constants={"NP": 5})

model("DiningPhilosophers_anim", module="DiningPhilosophers_anim", specification="Spec", alias="AnimAlias",
      constants={"N": 5})
