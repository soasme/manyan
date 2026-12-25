"""The models of the Examples' .cfg files of the same names."""

model("TestGraphs", module="TestGraphs", specification="Spec", constants={"null": ModelValue("null")},
      properties=["Termination", "Live", "Refinement"])
