"""The models of the Examples' .cfg files of the same names."""

model("Paxos", module="Paxos", specification="PaxosSpec",
      invariants=["PaxosTypeOK", "PaxosNontriviality"], properties=["PaxosConsistency"],
      symmetry="PaxosSymmetry",
      constants={"any_": ModelValue("any"), "none": ModelValue("none"),
                 "Replicas": {ModelValue("r1"), ModelValue("r2"), ModelValue("r3"), ModelValue("r4")},
                 "Values": {ModelValue("v1"), ModelValue("v2"), ModelValue("v3")},
                 "Ballots": {0, 1, 2},
                 "Quorums": {{ModelValue("r1"), ModelValue("r2"), ModelValue("r3")}, {ModelValue("r1"), ModelValue("r2"), ModelValue("r4")}, {ModelValue("r1"), ModelValue("r3"), ModelValue("r4")}, {ModelValue("r2"), ModelValue("r3"), ModelValue("r4")}}})
