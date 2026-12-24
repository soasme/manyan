"""The models of the Examples' .cfg files of the same names."""

model("TCommit", module="TCommit", specification="TCSpec", invariants=["TCTypeOK", "TCConsistent"],
      constants={"RM": {ModelValue("r1"), ModelValue("r2"), ModelValue("r3")}}, check_deadlock=False)
model("TwoPhase", module="TwoPhase", specification="TPSpec", invariants=["TPTypeOK"],
      constants={"RM": {ModelValue("r1"), ModelValue("r2"), ModelValue("r3")}})

model("2PCwithBTM", module="2PCwithBTM", specification="Spec", invariants=["TypeOK", "Consistency"],
      constants={"RM": {ModelValue("rm1"), ModelValue("rm2"), ModelValue("rm3")}, "RMMAYFAIL": True, "TMMAYFAIL": True})

model("PaxosCommit", module="PaxosCommit", specification="PCSpec", invariants=["PCTypeOK"],
      constants={"RM": {ModelValue("r1"), ModelValue("r2")}, "Acceptor": {ModelValue("a1"), ModelValue("a2"), ModelValue("a3")}, "Majority": {{ModelValue("a1"), ModelValue("a2")}, {ModelValue("a1"), ModelValue("a3")}, {ModelValue("a2"), ModelValue("a3")}}, "Ballot": {0, 1}})
