"""The models of the Examples' .cfg files of the same names."""

model("MCtcp", module="MCtcp", specification="Spec", invariants=["TypeOK", "Inv"], properties=["Prop"],
      constraints=["NoRetransmission"], action_constraints=["SingleActiveOpen"],
      constants={"A": ModelValue("A"), "B": ModelValue("B")}, replace={"Peers": "peers", "Init": "MCInit"})
