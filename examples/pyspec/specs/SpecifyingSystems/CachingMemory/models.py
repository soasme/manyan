"""The models of the Examples' .cfg files of the same names."""

model("MCInternalMemory", module="MCInternalMemory", specification="ISpec", invariants=["TypeInvariant"],
      constants={"Proc": {ModelValue("p1"), ModelValue("p2")}, "Adr": {ModelValue("a1"), ModelValue("a2"), ModelValue("a3")}, "Val": {ModelValue("v1"), ModelValue("v2")},
                 "NoVal": ModelValue("NoVal")},
      replace={"Send": "MCSend", "Reply": "MCReply", "InitMemInt": "MCInitMemInt"})

model("MCWriteThroughCache", module="MCWriteThroughCache", specification="Spec",
      invariants=["TypeInvariant", "Coherence", "LM_Inner_TypeInvariant"], properties=["LM_Inner_ISpec"],
      constants={"Proc": {ModelValue("p1"), ModelValue("p2")}, "Adr": {ModelValue("a1")}, "Val": {ModelValue("v1"), ModelValue("v2")},
                 "NoVal": ModelValue("NoVal"), "QLen": 1},
      replace={"Send": "MCSend", "Reply": "MCReply", "InitMemInt": "MCInitMemInt"})
