"""The models of the Examples' .cfg files of the same names."""

model("kvstore", module="kvstore", specification="Spec", invariants=["TypeOK"],
      constants={"Keys": {"A", "B", "C"}, "Vals": {ModelValue("X"), ModelValue("Y"), ModelValue("Z")}, "NIL": ModelValue("NIL"), "MISSING": "missing"})
