"""The models of the Examples' .cfg files of the same names."""

model("AsynchInterface", module="AsynchInterface", specification="Spec", invariants=["TypeInvariant"],
      constants={"Data": {ModelValue("d1"), ModelValue("d2"), ModelValue("d3")}})
model("Channel", module="Channel", specification="Spec", invariants=["TypeInvariant"],
      constants={"Data": {ModelValue("d1"), ModelValue("d2"), ModelValue("d3")}})

model("PrintValues", module="PrintValues")
