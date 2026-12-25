"""The models of the Examples' .cfg files of the same names."""

model("MC", module="MC", specification="spec_1293897152943429000", invariants=["inv_1293897152959430000"],
      properties=["prop_1293897152974431000"],
      constants={"p1": ModelValue("p1"), "p2": ModelValue("p2"), "p3": ModelValue("p3"),
                 "defaultInitValue": ModelValue("defaultInitValue")},
      replace={"Proc": "const_1293897152927428000"})
