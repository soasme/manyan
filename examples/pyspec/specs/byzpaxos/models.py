"""The models of the Examples' .cfg files of the same names."""

model("Consensus", module="Consensus", specification="LiveSpec", invariants=["TypeOK", "Inv"],
      properties=["Success"], check_deadlock=False, constants={"Value": {ModelValue("v1"), ModelValue("v2"), ModelValue("v3")}})

model("VoteProof", module="VoteProof", specification="Spec",
      invariants=["TypeOK", "VInv1", "VInv2", "VInv3", "VInv4"], properties=["Refines"], check_deadlock=False,
      constants={"Value": {ModelValue("v1"), ModelValue("v2")},
                 "Acceptor": {ModelValue("a1"), ModelValue("a2"), ModelValue("a3")},
                 "Quorum": {{ModelValue("a1"), ModelValue("a2")}, {ModelValue("a1"), ModelValue("a3")},
                            {ModelValue("a2"), ModelValue("a3")},
                            {ModelValue("a1"), ModelValue("a2"), ModelValue("a3")}},
                 "Ballot": {0, 1, 2}})
