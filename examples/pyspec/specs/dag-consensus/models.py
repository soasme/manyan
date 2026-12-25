"""The models of the Examples' .cfg files of the same names."""

model("BlockDagTest", module="BlockDagTest")

model("TLCSailfish1", module="TLCSailfish1", specification="TerminatingSpec",
      invariants=["TypeOK", "Agreement", "Liveness"], constraints=["StateConstraint"],
      constants={"n1": ModelValue("n1"), "n2": ModelValue("n2"), "n3": ModelValue("n3")})
