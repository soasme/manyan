"""The models of the Examples' .cfg files of the same names."""

model("SlushSmall", module="Slush", specification="Spec", invariants=["TypeInvariant"],
      constants={"Node": {ModelValue("n1"), ModelValue("n2"), ModelValue("n3")}, "SlushLoopProcess": {ModelValue("l1"), ModelValue("l2"), ModelValue("l3")},
                 "SlushQueryProcess": {ModelValue("q1"), ModelValue("q2"), ModelValue("q3")}, "HostMapping": {{ModelValue("n1"), ModelValue("l1"), ModelValue("q1")}, {ModelValue("n2"), ModelValue("l2"), ModelValue("q2")}, {ModelValue("n3"), ModelValue("l3"), ModelValue("q3")}},
                 "SlushIterationCount": 1, "SampleSetSize": 2, "PickFlipThreshold": 2,
                 "NoColor": ModelValue("NoColor"), "NoMessage": ModelValue("NoMessage")})

model("SlushMedium", module="Slush", specification="Spec", invariants=["TypeInvariant"],
      constants={"Node": {ModelValue("n1"), ModelValue("n2"), ModelValue("n3")}, "SlushLoopProcess": {ModelValue("l1"), ModelValue("l2"), ModelValue("l3")},
                 "SlushQueryProcess": {ModelValue("q1"), ModelValue("q2"), ModelValue("q3")}, "HostMapping": {{ModelValue("n1"), ModelValue("l1"), ModelValue("q1")}, {ModelValue("n2"), ModelValue("l2"), ModelValue("q2")}, {ModelValue("n3"), ModelValue("l3"), ModelValue("q3")}},
                 "SlushIterationCount": 4, "SampleSetSize": 1, "PickFlipThreshold": 1,
                 "NoColor": ModelValue("NoColor"), "NoMessage": ModelValue("NoMessage")})
