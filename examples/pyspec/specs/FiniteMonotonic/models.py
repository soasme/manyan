"""The models of the Examples' .cfg files of the same names."""

model("MCDistributedReplicatedLog", module="MCDistributedReplicatedLog", specification="Spec",
      invariants=["TypeOK", "BoundedLag"], properties=["AllExtending", "InSync"], view="DropCommonPrefix", check_deadlock=True,
      constants={"Servers": {ModelValue("n1"), ModelValue("n2"), ModelValue("n3")}, "Values": {ModelValue("v")}, "Lag": 3})
