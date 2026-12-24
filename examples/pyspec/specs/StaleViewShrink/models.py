"""The models of the Examples' .cfg files of the same names."""

model("StaleShrink", module="StaleShrink", specification="Spec", invariants=["TypeOK", "Safety", "Progress"],
      constants={"Nodes": {1, 2, 3, 4}, "R": 1, "L": 2, "D": 2, "Rule": "patient"})

model("StaleShrinkV3Cascade", module="StaleShrink", specification="Spec", invariants=["TypeOK", "Safety", "Progress"],
      constants={"Nodes": {1, 2, 3, 4}, "R": 1, "L": 2, "D": 4, "Rule": "tb"})

model("StaleShrinkV6TooShort", module="StaleShrink", specification="Spec", invariants=["TypeOK", "Safety", "Progress"],
      constants={"Nodes": {1, 2, 3, 4}, "R": 1, "L": 2, "D": 1, "Rule": "patient"})

model("StaleShrinkV6Wait2x", module="StaleShrink", specification="Spec", invariants=["TypeOK", "Safety", "Progress"],
      constants={"Nodes": {1, 2, 3, 4}, "R": 1, "L": 2, "D": 4, "Rule": "patient"})
