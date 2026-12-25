"""The models of the Examples' .cfg files of the same names."""

model("MCGermanControl", module="MCGermanControl", specification="Spec",
      invariants=["TypeOK", "Coherence"], properties=["Refinement"], symmetry="Symmetry",
      constants={"NODE": {ModelValue("n1"), ModelValue("n2")},
                 "NoNode": ModelValue("noNode"), "Other": ModelValue("other")})

model("MCGermanCMPWithMutex", module="MCGermanCMPWithMutex", specification="Spec",
      invariants=["TypeOK", "Coherence", "Lemma_1"], symmetry="Symmetry",
      constants={"NODE": {ModelValue("n1"), ModelValue("n2")},
                 "Other": ModelValue("other"), "NoNode": ModelValue("noNode")})

model("MCGermanData", module="MCGermanData", specification="Spec",
      invariants=["TypeOK", "Coherence", "DataProp", "TransactionConsistency", "DirectoryAccurate",
                  "ExclusiveIsolation", "WritebackCarriesLatest"],
      properties=["Refinement"], symmetry="Symmetry",
      constants={"NODE": {ModelValue("n1"), ModelValue("n2")}, "DATA": {ModelValue("d1"), ModelValue("d2")},
                 "NoData": ModelValue("noData"), "NoNode": ModelValue("noNode")})
