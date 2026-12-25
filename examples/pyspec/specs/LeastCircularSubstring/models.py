"""The models of the Examples' .cfg files of the same names."""

model("MCLeastCircularSubstringMedium", module="MCLeastCircularSubstring", specification="Spec",
      invariants=["TypeInvariant", "Correctness"], constants={"CharSetSize": 3, "MaxStringLength": 8},
      replace={"CharacterSet": "MCCharacterSet", "ZSequences": {"Nat": "ZSeqNat"}})

model("MCLeastCircularSubstringSmall", module="MCLeastCircularSubstring", specification="Spec",
      invariants=["TypeInvariant", "Correctness"], constants={"CharSetSize": 2, "MaxStringLength": 6},
      replace={"CharacterSet": "MCCharacterSet", "ZSequences": {"Nat": "ZSeqNat"}})
