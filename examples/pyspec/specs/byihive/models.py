"""The models of the Examples' .cfg files of the same names."""

model("VoucherLifeCycle", module="VoucherLifeCycle", specification="VSpec", invariants=["VTypeOK", "VConsistent"],
      check_deadlock=False, constants={"V": {ModelValue("v1"), ModelValue("v2"), ModelValue("v3")}})
