"""The models of the Examples' .cfg files of the same names."""

model("SlidingPuzzles", module="SlidingPuzzles", init="Init", next="Next", invariants=["TypeOK", "KlotskiGoal"])

model("SlidingPuzzles_anim", module="SlidingPuzzles_anim", init="Init", next="Next", alias="AnimAlias",
      invariants=["TypeOK", "KlotskiGoal"])
