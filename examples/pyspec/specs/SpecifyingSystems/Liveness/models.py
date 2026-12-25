"""The models of the Examples' .cfg files of the same names."""

model("LiveHourClock", module="LiveHourClock", specification="LSpec",
      properties=["AlwaysTick", "AllTimes", "TypeInvariance"])

model("MCLiveInternalMemory", module="MCLiveInternalMemory", specification="LISpec",
      properties=["LivenessProperty", "Liveness"],
      constants={"Proc": {ModelValue("p1"), ModelValue("p2")}, "Adr": {ModelValue("a1"), ModelValue("a2"), ModelValue("a3")}, "Val": {ModelValue("v1"), ModelValue("v2")},
                 "NoVal": ModelValue("NoVal")},
      replace={"Send": "MCSend", "Reply": "MCReply", "InitMemInt": "MCInitMemInt"})

model("MCLiveWriteThroughCache", module="MCLiveWriteThroughCache", specification="LSpec",
      properties=["LM_Inner_LISpec", "LM_Inner_Liveness"],
      constants={"Proc": {ModelValue("p1"), ModelValue("p2")}, "Adr": {ModelValue("a1")}, "Val": {ModelValue("v1"), ModelValue("v2")},
                 "NoVal": ModelValue("NoVal"), "QLen": 1},
      replace={"Send": "MCSend", "Reply": "MCReply", "InitMemInt": "MCInitMemInt"})
