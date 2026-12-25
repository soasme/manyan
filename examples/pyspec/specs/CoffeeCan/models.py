"""The models of the Examples' .cfg files of the same names."""

model("CoffeeCan100Beans", module="CoffeeCan", specification="Spec",
      properties=["EventuallyTerminates", "MonotonicDecrease", "LoopInvariant", "TerminationHypothesis"],
      invariants=["TypeInvariant"], constants={"MaxBeanCount": 100})

model("CoffeeCan1000Beans", module="CoffeeCan", specification="Spec",
      properties=["EventuallyTerminates", "MonotonicDecrease", "LoopInvariant", "TerminationHypothesis"],
      invariants=["TypeInvariant"], constants={"MaxBeanCount": 1000})
