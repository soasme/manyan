"""The models of the Examples' .cfg files of the same names."""

model("Lock", module="Lock", specification="Spec", invariants=["TypeOK", "LockInv"])

model("Peterson", module="Peterson", specification="Spec", invariants=["TypeOK", "Inv"], properties=["LSpec"])

model("LockHS", module="LockHS", specification="SpecHS", invariants=["TypeOKHS", "InvHS", "LockInv"],
      properties=["Spec", "PSpec"])
