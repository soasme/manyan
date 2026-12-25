"""The models of the Examples' .cfg files of the same names."""

model("kvstore", module="kvstore", specification="Spec", invariants=["TypeOK"],
      constants={"Keys": {"A", "B", "C"}, "Vals": {ModelValue("X"), ModelValue("Y"), ModelValue("Z")}, "NIL": ModelValue("NIL"), "MISSING": "missing"})

model("MCbtree", module="MCbtree", specification="Spec",
      invariants=["TypeOk", "InnersMustHaveLast", "LeavesCantHaveLast", "KeyOrderPreserved",
                  "KeysInLeavesAreUnique", "FreeNodesRemain"],
      constants={"READY": ModelValue("ready"),
                 "GET_VALUE": ModelValue("get_value"),
                 "FIND_LEAF_TO_ADD": ModelValue("find_leaf_to_add"),
                 "WHICH_TO_SPLIT": ModelValue("which_to_split"),
                 "ADD_TO_LEAF": ModelValue("add_to_leaf"),
                 "SPLIT_ROOT_LEAF": ModelValue("split_root_leaf"),
                 "SPLIT_ROOT_INNER": ModelValue("split_root_inner"),
                 "SPLIT_INNER": ModelValue("split_inner"),
                 "SPLIT_LEAF": ModelValue("split_leaf"),
                 "UPDATE_LEAF": ModelValue("update_leaf"),
                 "NIL": ModelValue("nil"),
                 "MISSING": ModelValue("missing"),
                 "Vals": {ModelValue("x"), ModelValue("y"), ModelValue("z")}, "MaxOccupancy": 2, "MaxNode": 8, "MaxKey": 4},
      replace={"Keys": "MCKeys", "Nodes": "MCNodes"})
