"""The models of the Examples' .cfg files of the same names."""

model("MCFlashWithMutex", module="MCFlashWithMutex", specification="Spec", symmetry="Symmetry",
      constants={"NODE": {ModelValue("n1"), ModelValue("n2")}, "DATA": {ModelValue("d1"), ModelValue("d2")},
                 "Undefined": ModelValue("Undefined")},
      invariants=["TypeOK", "CacheStateProp", "CacheDataProp", "MemDataProp", "Lemma_1", "Lemma_2", "Lemma_3", "Lemma_4", "Lemma_5"])

model("MCFlashWithMutexLive", module="MCFlashWithMutexLive", specification="FairSpec",
      constants={"NODE": {ModelValue("n1"), ModelValue("n2")}, "DATA": {ModelValue("d1"), ModelValue("d2")},
                 "Undefined": ModelValue("Undefined")},
      properties=["ReqProgress", "DirProgress", "UniProgress", "InvProgress", "RpProgress", "WbProgress", "ShWbProgress", "NakcProgress"])
