"""The models of the Examples' .cfg files of the same names."""

model("TokenRing", module="TokenRing", specification="Spec", invariants=["TypeOK"], properties=["Stab"],
      alias="Alias", check_deadlock=False, constants={"N": 6, "M": 6})
