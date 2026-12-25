"""The models of the Examples' .cfg files of the same names."""

model("MCCheckpointCoordination", module="MCCheckpointCoordination", specification="Spec",
      invariants=["TypeInvariant", "SafetyInvariant"], constraints=["StateConstraint"], symmetry="NodeSymmetry",
      constants={"Node": {ModelValue("n1"), ModelValue("n2"), ModelValue("n3")}, "Majority": 2, "MaxLog": 3, "MaxNat": 5,
                 "NoNode": ModelValue("NoNode"), "NoCheckpointLease": ModelValue("NoCheckpointLease")},
      replace={"Nat": "MCNat", "LogIndex": "MCLogIndex"})

model("MCCheckpointCoordinationFailure", module="MCCheckpointCoordination", specification="Spec",
      invariants=["TypeInvariant", "SafetyInvariant"], constraints=["StateConstraint"], symmetry="NodeSymmetry",
      constants={"Node": {ModelValue("n1"), ModelValue("n2"), ModelValue("n3")}, "Majority": 2, "MaxLog": 3, "MaxNat": 5,
                 "NoNode": ModelValue("NoNode"), "NoCheckpointLease": ModelValue("NoCheckpointLease")},
      replace={"Nat": "MCNat", "LogIndex": "MCLogIndex", "ShouldReplaceLease": "IncorrectlyOptimizedShouldReplaceLease"})
