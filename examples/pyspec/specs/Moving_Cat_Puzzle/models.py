"""The models of the Examples' .cfg files of the same names."""

model("CatEvenBoxes", module="Cat", specification="Spec", invariants=["TypeOK"], properties=["Victory"],
      constants={"Number_Of_Boxes": 6})
model("CatOddBoxes", module="Cat", specification="Spec", invariants=["TypeOK"], properties=["Victory"],
      constants={"Number_Of_Boxes": 5})
