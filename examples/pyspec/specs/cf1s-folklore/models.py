"""The models of the Examples' .cfg files of the same names."""

model("cf1s_folklore", module="cf1s_folklore", specification="Spec", invariants=["TypeOK"],
      properties=["OneStep0_Ltl", "OneStep1_Ltl"], constants={"N": 4, "T": 1, "F": 1})
