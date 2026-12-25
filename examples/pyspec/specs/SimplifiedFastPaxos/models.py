"""The models of the Examples' .cfg files of the same names."""

model("Paxos", module="Paxos", specification="PaxosSpec",
      invariants=["PaxosTypeOK", "PaxosNontriviality"], properties=["PaxosConsistency"],
      symmetry="PaxosSymmetry",
      constants={"any_": ModelValue("any"), "none": ModelValue("none"),
                 "Replicas": {ModelValue("r1"), ModelValue("r2"), ModelValue("r3"), ModelValue("r4")},
                 "Values": {ModelValue("v1"), ModelValue("v2"), ModelValue("v3")},
                 "Ballots": {0, 1, 2},
                 "Quorums": {{ModelValue("r1"), ModelValue("r2"), ModelValue("r3")}, {ModelValue("r1"), ModelValue("r2"), ModelValue("r4")}, {ModelValue("r1"), ModelValue("r3"), ModelValue("r4")}, {ModelValue("r2"), ModelValue("r3"), ModelValue("r4")}}})

model("FastPaxos", module="FastPaxos", specification="FastSpec",
      invariants=["FastTypeOK", "FastNontriviality"], properties=["PaxosConsistency"], symmetry="PaxosSymmetry",
      constants={"any_": ModelValue("any"), "none": ModelValue("none"),
                 "Replicas": {ModelValue("r1"), ModelValue("r2"), ModelValue("r3"), ModelValue("r4")},
                 "Values": {ModelValue("v1"), ModelValue("v2"), ModelValue("v3")},
                 "Ballots": {0, 1, 2, 3, 4}, "FastBallots": {1, 3},
                 "Quorums": {{ModelValue("r1"), ModelValue("r2"), ModelValue("r3")}, {ModelValue("r1"), ModelValue("r2"), ModelValue("r4")}, {ModelValue("r1"), ModelValue("r3"), ModelValue("r4")}, {ModelValue("r2"), ModelValue("r3"), ModelValue("r4")}},
                 "FastQuorums": {{ModelValue("r1"), ModelValue("r2"), ModelValue("r3")}, {ModelValue("r1"), ModelValue("r2"), ModelValue("r4")}, {ModelValue("r1"), ModelValue("r3"), ModelValue("r4")}, {ModelValue("r2"), ModelValue("r3"), ModelValue("r4")}}})
