"""The models of the Examples' .cfg files of the same names."""

model("ABCorrectness", module="ABCorrectness", specification="ABCSpec", invariants=["TypeInv"],
      constants={"Data": {ModelValue("d1"), ModelValue("d2")}})
