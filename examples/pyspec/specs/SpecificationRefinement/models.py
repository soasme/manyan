"""The models of the Examples' .cfg files of the same names."""

model("abstract", module="abstract", specification="Spec", check_deadlock=False)
model("good", module="good", specification="Spec", properties=["Refinement", "RefinesBad"], check_deadlock=False)
model("bad", module="bad", specification="Spec", properties=["Refinement"], check_deadlock=False)
