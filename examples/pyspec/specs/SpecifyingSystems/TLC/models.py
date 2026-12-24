"""The models of the Examples' .cfg files of the same names."""

model("ABCorrectness", module="ABCorrectness", specification="ABCSpec", invariants=["TypeInv"],
      constants={"Data": {ModelValue("d1"), ModelValue("d2")}})

model("MCAlternatingBit", module="MCAlternatingBit", specification="ABSpec", invariants=["ABTypeInv"],
      properties=["ABCSpec", "SentLeadsToRcvd"], constraints=["SeqConstraint"],
      constants={"Data": {ModelValue("d1"), ModelValue("d2")}, "msgQLen": 2, "ackQLen": 2})
