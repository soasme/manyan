"""The models of the Examples' .cfg files of the same names."""

model("MCConsensus", module="MCConsensus", specification="Spec", invariants=["Inv"], check_deadlock=False,
      constants={"a": ModelValue("a"), "b": ModelValue("b"), "c": ModelValue("c")}, replace={"Value": "const_156017750645611000"})

model("MCVoting", module="MCVoting", specification="Spec", invariants=["Inv"],
      properties=["prop_156180051387248000"], check_deadlock=False, constants={"a1": ModelValue("a1"), "a2": ModelValue("a2"), "a3": ModelValue("a3"), "v1": ModelValue("v1"), "v2": ModelValue("v2")},
      replace={"Acceptor": "const_156180051387243000", "Value": "const_156180051387244000",
               "Quorum": "const_156180051387245000", "Ballot": "def_ov_156180051387246000"})

model("MCPaxosSmall", module="MCPaxos", specification="Spec", invariants=["Inv"],
      properties=["prop_1560336937635612000"],
      constants={"MaxBallot": 2, "a1": ModelValue("a1"), "a2": ModelValue("a2"), "a3": ModelValue("a3"), "v1": ModelValue("v1"), "v2": ModelValue("v2"), "None_": ModelValue("None")},
      replace={"Acceptor": "const_1560336937634605000", "Value": "const_1560336937634606000",
               "Quorum": "const_1560336937634607000", "Ballot": "def_ov_1560336937634609000",
               "Voting": {"Ballot": "def_ov_1560336937634610000"}})

model("MCPaxosTiny", module="MCPaxos", specification="Spec", invariants=["Inv"],
      properties=["prop_1560336937635612000"],
      constants={"MaxBallot": 1, "a1": ModelValue("a1"), "a2": ModelValue("a2"), "a3": ModelValue("a3"), "v1": ModelValue("v1"), "v2": ModelValue("v2"), "None_": ModelValue("None")},
      replace={"Acceptor": "const_1560336937634605000", "Value": "const_1560336937634606000",
               "Quorum": "const_1560336937634607000", "Ballot": "def_ov_1560336937634609000",
               "Voting": {"Ballot": "def_ov_1560336937634610000"}})
