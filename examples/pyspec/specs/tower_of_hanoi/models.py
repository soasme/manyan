"""The models of the Examples' .cfg files of the same names."""

model("Hanoi_anim", module="Hanoi_anim", init="Init", next="Next", alias="AnimAlias", invariants=["NotSolved"],
      constants={"D": 3, "N": 3})
