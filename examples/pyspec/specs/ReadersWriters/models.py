"""The models of the Examples' .cfg files of the same names."""

model("MC", module="MC", specification="Spec", invariants=["TypeOK", "Safety"], properties=["Liveness"],
      replace={"NumActors": "n"})
