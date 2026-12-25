"""The models of the Examples' .cfg files of the same names."""

model("BufferedRandomAccessFile", module="BufferedRandomAccessFile", specification="Spec",
      invariants=["TypeOK", "Inv1", "Inv3", "Inv4", "Inv5"],
      properties=["Inv2CanAlwaysBeRestored", "Safety", "FlushBufferCorrect", "SeekCorrect", "SeekEstablishesInv2",
                  "Write1Correct", "Read1Correct", "WriteAtMostCorrect", "ReadCorrect"],
      symmetry="Symmetry", alias="Alias",
      constants={"Symbols": {ModelValue("A"), ModelValue("B")}, "ArbitrarySymbol": ModelValue("ArbitrarySymbol"), "MaxOffset": 3,
                 "BuffSz": 2})
