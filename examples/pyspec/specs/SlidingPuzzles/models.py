"""The models of the Examples' .cfg files of the same names."""

model("SlidingPuzzles", module="SlidingPuzzles", init="Init", next="Next", invariants=["TypeOK", "KlotskiGoal"])
