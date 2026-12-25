"""The models of the Examples' .cfg files of the same names."""

model("MCConsensus", module="MCConsensus", specification="ISpec", invariants=["Inv"],
      check_deadlock=False, constants={"Value": {"a", "b", "c"}})

model("MCVoting", module="MCVoting", specification="Spec", invariants=["Inv"], properties=["ConsensusSpecBar"],
      symmetry="MCSymmetry", check_deadlock=False, constants={"a1": ModelValue("a1"), "a2": ModelValue("a2"), "a3": ModelValue("a3"), "v1": ModelValue("v1"), "v2": ModelValue("v2")},
      replace={"Acceptor": "MCAcceptor", "Value": "MCValue", "Quorum": "MCQuorum", "Ballot": "MCBallot"})

model("MCPaxos", module="MCPaxos", specification="Spec", invariants=["Inv1", "Inv2", "Inv3", "Inv4"],
      properties=["VotingSpecBar"], symmetry="MCSymmetry",
      constants={"a1": ModelValue("a1"), "a2": ModelValue("a2"), "a3": ModelValue("a3"), "v1": ModelValue("v1"), "v2": ModelValue("v2"), "None_": ModelValue("None")},
      replace={"Acceptor": "MCAcceptor", "Value": "MCValue", "Quorum": "MCQuorum", "Ballot": "MCBallot",
               "Voting": {"Ballot": "MCBallot"}})
