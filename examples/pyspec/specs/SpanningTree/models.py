"""The models of the Examples' .cfg files of the same names."""

model("SpanTree", module="SpanTree", specification="Spec", invariants=["TypeOK"],
      properties=["Liveness", "Safety"], check_deadlock=False,
      constants={"Nodes": {ModelValue("n1"), ModelValue("n2"), ModelValue("n3"), ModelValue("n4"), ModelValue("n5")}, "Edges": {{ModelValue("n1"), ModelValue("n2")}, {ModelValue("n1"), ModelValue("n3")}, {ModelValue("n2"), ModelValue("n3")}, {ModelValue("n2"), ModelValue("n4")}, {ModelValue("n3"), ModelValue("n4")}, {ModelValue("n3"), ModelValue("n5")}, {ModelValue("n4"), ModelValue("n5")}},
                 "MaxCardinality": 6, "Root": ModelValue("n1")})

model("SpanTreeTest4Nodes", module="SpanTreeTest", specification="Spec", invariants=["TypeOK"],
      properties=["Liveness", "Safety"], check_deadlock=False,
      constants={"Nodes": {ModelValue("n1"), ModelValue("n2"), ModelValue("n3"), ModelValue("n4")}, "MaxCardinality": 5, "Root": ModelValue("n1")})

model("SpanTreeRandom", module="SpanTreeRandom", specification="Spec",
      constants={"Nodes": {ModelValue("n1"), ModelValue("n2"), ModelValue("n3"), ModelValue("n4"),
                           ModelValue("n5"), ModelValue("n6")},
                 "MaxCardinality": 6, "Root": ModelValue("n1")},
      invariants=["TypeOK"], properties=["Liveness", "Safety"], check_deadlock=False)
