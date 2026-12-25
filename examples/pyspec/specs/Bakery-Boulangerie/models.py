"""The models of the Examples' .cfg files of the same names."""

model("MCBakery", module="MCBakery", specification="ISpec", invariants=["MutualExclusion", "TypeOK", "Inv"],
      constants={"N": 2, "MaxNat": 2}, replace={"Nat": "NatOverride"}, check_deadlock=False)

model("MCBoulanger", module="MCBoulanger", specification="Spec", invariants=["MutualExclusion", "TypeOK", "Inv"],
      constants={"N": 3, "MaxNat": 3}, replace={"Nat": "NatOverride"}, constraints=["StateConstraint"])
