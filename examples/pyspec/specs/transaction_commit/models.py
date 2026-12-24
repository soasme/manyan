"""The models of the Examples' .cfg files of the same names."""

model("TCommit", module="TCommit", specification="TCSpec", invariants=["TCTypeOK", "TCConsistent"],
      constants={"RM": {ModelValue("r1"), ModelValue("r2"), ModelValue("r3")}}, check_deadlock=False)
model("TwoPhase", module="TwoPhase", specification="TPSpec", invariants=["TPTypeOK"],
      constants={"RM": {ModelValue("r1"), ModelValue("r2"), ModelValue("r3")}})
