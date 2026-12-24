"""The models of the Examples' .cfg files of the same names."""

model("MCLamportMutex", module="MCLamportMutex", specification="Spec",
      invariants=["TypeOK", "BoundedNetwork", "Mutex"], constraints=["ClockConstraint"],
      constants={"N": 3, "MaxNat": 7, "maxClock": 6}, replace={"Nat": "NatOverride"})
