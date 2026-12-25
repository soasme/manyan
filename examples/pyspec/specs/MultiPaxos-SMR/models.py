"""The models of the Examples' .cfg files of the same names."""

model("MultiPaxos_MC_small", module="MultiPaxos_MC", specification="Spec", symmetry="SymmetricPerms",
      constants={"Replicas": {ModelValue("s1"), ModelValue("s2"), ModelValue("s3")},
                 "Writes": {ModelValue("w1")}, "Reads": {ModelValue("r1")}},
      replace={"MaxBallot": "ConstMaxBallot"}, invariants=["TypeOK", "Linearizability"], check_deadlock=True)
